/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Spans of a bitstring input

A log-space algorithm cannot copy a field of its input to a work tape; it reads the input in
place. A `Span` names an arithmetic progression of input positions (start, stride, length), so a
self-delimiting block (`MetaMathlibExt.BitstringEncoding.delimit`) nested inside other blocks is
again a span, with the stride doubled at each level of nesting.

* `blockLen?`: the payload length of the self-delimiting block at the front of a span, found by
  a scan with one counter; `payload` and `rest` split a span at that block.
* `Represents x f L`: the span `f` of `x` fits `x` and holds the bits of the list `L`.
* `Represents.delimit_append`: if `f` represents `delimit P ++ R`, the scan returns `|P|`,
  `payload x f` represents `P` and `rest x f` represents `R`.
* `Span.Fits`: all positions of a span are inside the input; `payload` and `rest` preserve it
  for every input, well formed or not.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON

open MetaMathlibExt.BitstringEncoding

/-- **Spans of a bitstring.** A span names the positions
$s, s + d, s + 2d, \dots, s + (\ell - 1) d$ of a bitstring, for a start $s$, a stride $d$ and a
length $\ell$; its $k$-th bit is the bit at position $s + d k$. -/
structure Span where
  /-- The position of bit `0`. -/
  start : ℕ
  /-- The distance between consecutive bits. -/
  stride : ℕ
  /-- The number of bits. -/
  len : ℕ
deriving DecidableEq, Repr

namespace Span

/-- **The bits of a span.** The $k$-th bit of a span with start $s$ and stride $d$ in a
bitstring $x$ is the bit of $x$ at position $s + d k$, and false past the end of $x$. -/
def bit (x : List Bool) (f : Span) (k : ℕ) : Bool :=
  x.getD (f.start + f.stride * k) false

/-- **Subspans.** The subspan of a span $f$ at offset $a$ with stride factor $e$ and length
$\ell$ consists of the bits $a, a + e, \dots, a + (\ell - 1) e$ of $f$. -/
def sub (f : Span) (a e l : ℕ) : Span :=
  ⟨f.start + f.stride * a, f.stride * e, l⟩

/-- **The end of a span.** The end of a span with start $s$, stride $d$ and length $\ell$ is
the position $s + d \ell$, one stride past its last bit. -/
def stop (f : Span) : ℕ :=
  f.start + f.stride * f.len

/-- **The whole bitstring as a span.** The span of all positions $0, 1, \dots, |x| - 1$ of a
bitstring $x$. -/
def whole (x : List Bool) : Span :=
  ⟨0, 1, x.length⟩

/-- **Spans that fit a bitstring.** A span fits a bitstring $x$ when its stride is positive
and its end is at most $|x|$; then all its bits are bits of $x$. -/
structure Fits (x : List Bool) (f : Span) : Prop where
  stride_pos : 0 < f.stride
  stop_le : f.stop ≤ x.length

/-- **Bits of a subspan.** Bit $k$ of the subspan of $f$ at offset $a$ with stride factor $e$ is bit
$a + ek$ of $f$. -/
theorem bit_sub (x : List Bool) (f : Span) (a e l k : ℕ) :
    (f.sub a e l).bit x k = f.bit x (a + e * k) := by
  simp only [bit, sub]
  congr 1
  ring

/-- **Bits of the whole span.** Bit $k$ of the whole span of $x$ is the $k$-th entry of $x$ (false
past the end). -/
theorem bit_whole (x : List Bool) (k : ℕ) : (whole x).bit x k = x.getD k false := by
  simp [bit, whole]

/-- **The whole span fits.** The whole span of $x$ fits $x$. -/
theorem fits_whole (x : List Bool) : (whole x).Fits x :=
  ⟨by simp [whole], by simp [whole, stop]⟩

/-- **Subspans fit.** If $f$ fits $x$, $e > 0$ and $a + e\ell \le |f|$, then the subspan of $f$ at
offset $a$ with stride factor $e$ and length $\ell$ fits $x$. -/
theorem Fits.sub {x : List Bool} {f : Span} (h : f.Fits x) {a e l : ℕ} (he : 0 < e)
    (hl : a + e * l ≤ f.len) : (f.sub a e l).Fits x := by
  obtain ⟨hs, hstop⟩ := h
  refine ⟨Nat.mul_pos hs he, ?_⟩
  have : f.stride * (a + e * l) ≤ f.stride * f.len := Nat.mul_le_mul_left _ hl
  simp only [stop, Span.sub] at hstop ⊢
  nlinarith

/-- **Start bound.** The start of a span that fits $x$ is at most $|x|$. -/
theorem Fits.start_le {x : List Bool} {f : Span} (h : f.Fits x) : f.start ≤ x.length := by
  have := h.stop_le
  simp only [stop] at this
  omega

/-- **Length bound.** The length of a span that fits $x$ is at most $|x|$. -/
theorem Fits.len_le {x : List Bool} {f : Span} (h : f.Fits x) : f.len ≤ x.length := by
  have h1 : f.len ≤ f.stride * f.len := Nat.le_mul_of_pos_left _ h.stride_pos
  have := h.stop_le
  simp only [stop] at this
  omega

/-- **Bit positions are inside the input.** If $f$ fits $x$ and $k < |f|$, the position $s + dk$ of
bit $k$ of $f$ is less than $|x|$. -/
theorem Fits.pos_lt {x : List Bool} {f : Span} (h : f.Fits x) {k : ℕ} (hk : k < f.len) :
    f.start + f.stride * k < x.length := by
  have : f.stride * k < f.stride * f.len := Nat.mul_lt_mul_of_pos_left hk h.stride_pos
  have := h.stop_le
  simp only [stop] at this
  omega

end Span

open Cslib.Complexity.USTCON.Span

/-- **The block scan from an index.** With `fuel` steps left, checks bit $2k$ of $f$: false
returns $k$; true with bit $2k + 1$ present continues at $k + 1$; anything else fails. -/
def blockLenAux (x : List Bool) (f : Span) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, k =>
    if 2 * k < f.len then
      if f.bit x (2 * k) then
        if 2 * k + 1 < f.len then blockLenAux x f fuel (k + 1) else none
      else some k
    else none

/-- **Length of a self-delimiting block.** Reading the bits $f_0, f_1, \dots$ of a span $f$ of
a bitstring $x$, returns the least $k$ with $2k < |f|$ such that $f_{2j} = \mathrm{true}$ and
$2j + 1 < |f|$ for all $j < k$ and $f_{2k} = \mathrm{false}$, and fails if there is none: the
payload length of the self-delimiting block at the front of $f$. It scans with one counter. -/
def blockLen? (x : List Bool) (f : Span) : Option ℕ :=
  blockLenAux x f f.len 0

/-- **Payload of a self-delimiting block.** If the span $f$ of $x$ starts with a
self-delimiting block of payload length $k$, the subspan of $f$ at offset $1$ with stride
factor $2$ and length $k$ (the payload bits); otherwise the empty subspan at offset $0$ with
stride factor $2$. -/
def payload (x : List Bool) (f : Span) : Span :=
  match blockLen? x f with
  | some k => f.sub 1 2 k
  | none => f.sub 0 2 0

/-- **The rest after a self-delimiting block.** If the span $f$ of $x$ starts with a
self-delimiting block of payload length $k$, the subspan of $f$ at offset $2k + 1$ with stride
factor $1$ and length $|f| - (2k + 1)$; otherwise the empty subspan at offset $0$ with stride
factor $1$. -/
def rest (x : List Bool) (f : Span) : Span :=
  match blockLen? x f with
  | some k => f.sub (2 * k + 1) 1 (f.len - (2 * k + 1))
  | none => f.sub 0 1 0

/-- **The block scan stays inside the span.** If the block scan from any index returns $k$, then $2k
< |f|$. -/
theorem blockLenAux_lt {x : List Bool} {f : Span} :
    ∀ {fuel k₀ k : ℕ}, blockLenAux x f fuel k₀ = some k → 2 * k < f.len
  | 0, _, _, h => by simp [blockLenAux] at h
  | fuel + 1, k₀, k, h => by
    simp only [blockLenAux] at h
    split_ifs at h with h1 h2 h3
    · exact blockLenAux_lt h
    · cases h; exact h1

/-- **The block length fits.** If the block scan of $f$ returns $k$, then $2k < |f|$. -/
theorem blockLen?_lt {x : List Bool} {f : Span} {k : ℕ} (h : blockLen? x f = some k) :
    2 * k < f.len :=
  blockLenAux_lt h

/-- **Stride of a payload.** The payload span of $f$ has twice the stride of $f$. -/
theorem stride_payload (x : List Bool) (f : Span) : (payload x f).stride = f.stride * 2 := by
  unfold payload; split <;> rfl

/-- **Stride of a rest.** The rest span of $f$ has the stride of $f$. -/
theorem stride_rest (x : List Bool) (f : Span) : (rest x f).stride = f.stride := by
  unfold rest; split <;> simp [Span.sub]

/-- **Payloads fit.** If $f$ fits $x$, so does the payload span of $f$. -/
theorem Span.Fits.payload {x : List Bool} {f : Span} (h : f.Fits x) : (payload x f).Fits x := by
  unfold USTCON.payload
  split
  · next k hk => exact h.sub (by norm_num) (by have := blockLen?_lt hk; omega)
  · exact h.sub (by norm_num) (by omega)

/-- **Rests fit.** If $f$ fits $x$, so does the rest span of $f$. -/
theorem Span.Fits.rest {x : List Bool} {f : Span} (h : f.Fits x) : (rest x f).Fits x := by
  unfold USTCON.rest
  split
  · next k hk => exact h.sub (by norm_num) (by have := blockLen?_lt hk; omega)
  · exact h.sub (by norm_num) (by omega)

/-- **Rests shrink.** If the rest span of $f$ is nonempty, it is shorter than $f$. -/
theorem len_rest_lt {x : List Bool} {f : Span} (h : (rest x f).len ≠ 0) :
    (rest x f).len < f.len := by
  cases hk : blockLen? x f with
  | none => simp [rest, hk, Span.sub] at h
  | some k =>
    have := blockLen?_lt hk
    simp only [rest, hk, Span.sub] at h ⊢
    omega

/-! ### Spans that represent lists -/

/-- **A span represents a list.** A span $f$ of a bitstring $x$ represents a list of
booleans $L$ when $f$ fits $x$, has length $|L|$, and its $k$-th bit is the $k$-th entry of
$L$ for every $k < |L|$. -/
structure Represents (x : List Bool) (f : Span) (L : List Bool) : Prop where
  len_eq : f.len = L.length
  fits : f.Fits x
  bit_eq : ∀ k < L.length, f.bit x k = L.getD k false

/-- **Transport along list equality.** If $f$ represents $L$ and $L = L'$, then $f$ represents $L'$.
-/
theorem Represents.of_eq {x : List Bool} {f : Span} {L L' : List Bool} (h : Represents x f L)
    (e : L = L') : Represents x f L' :=
  e ▸ h

/-- **The whole span represents the input.** The whole span of $x$ represents $x$. -/
theorem represents_whole (x : List Bool) : Represents x (whole x) x :=
  ⟨rfl, fits_whole x, fun k _ => bit_whole x k⟩

/-- **Parsing one block inverts `delimit`.** Parsing one self-delimiting block from $L$ returns $(P,
R)$ exactly when $L = \mathrm{delimit}(P) \mathbin{+\!\!+} R$. -/
theorem undelimit_eq_some_iff {L P R : List Bool} :
    undelimit L = some (P, R) ↔ L = delimit P ++ R := by
  refine ⟨fun h => ?_, fun h => h ▸ undelimit_delimit P R⟩
  induction P generalizing L with
  | nil =>
    match L, h with
    | false :: L', h => simp [undelimit] at h; simp [delimit, h]
    | true :: b :: L', h =>
      simp only [undelimit, Option.map_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      simp at h
  | cons p P ih =>
    match L, h with
    | false :: L', h => simp [undelimit] at h
    | true :: b :: L', h =>
      simp only [undelimit, Option.map_eq_some_iff] at h
      obtain ⟨⟨P', R'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq, List.cons.injEq] at h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
      simp [delimit, ih h1]

/-- **The block scan parses a block.** If $f$ represents $L$ and $|f| \le \mathit{fuel} + k$, the
block scan from index $k$ returns $k$ plus the payload length of the block parsed from $L$ with its
first $2k$ entries dropped, and fails when that parse fails. -/
theorem blockLenAux_eq {x : List Bool} {f : Span} {L : List Bool} (h : Represents x f L) :
    ∀ fuel k, f.len ≤ fuel + k →
      blockLenAux x f fuel k = (undelimit (L.drop (2 * k))).map (fun p => k + p.1.length) := by
  have hlen := h.len_eq
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    rw [List.drop_of_length_le (by omega)]
    rfl
  | succ fuel ih =>
    intro k hk
    simp only [blockLenAux]
    by_cases h1 : 2 * k < f.len
    · have hb := h.bit_eq (2 * k) (by omega)
      rw [List.getD_eq_getElem _ _ (by omega)] at hb
      rw [List.drop_eq_getElem_cons (by omega)]
      simp only [h1, hb, ↓reduceIte]
      cases hL : L[2 * k]
      · simp [undelimit]
      · by_cases h2 : 2 * k + 1 < f.len
        · simp only [h2, ↓reduceIte]
          rw [List.drop_eq_getElem_cons (by omega), ih (k + 1) (by omega),
            show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
          simp only [undelimit, Option.map_map]
          congr 1
          funext p
          simp; ring
        · simp only [h2, ↓reduceIte]
          rw [List.drop_of_length_le (by omega)]
          rfl
    · simp only [h1, ↓reduceIte]
      rw [List.drop_of_length_le (by omega)]
      rfl

/-- **The block scan parses a block.** If $f$ represents $L$, the block scan of $f$ returns the
payload length of the self-delimiting block parsed from the front of $L$, and fails exactly when
that parse fails. -/
theorem Represents.blockLen?_eq {x : List Bool} {f : Span} {L : List Bool}
    (h : Represents x f L) : blockLen? x f = (undelimit L).map (fun p => p.1.length) := by
  rw [blockLen?, blockLenAux_eq h f.len 0 (by omega)]
  simp

/-- **Payload bits of a self-delimiting block.** For $k < |P|$, entry $1 + 2k$ of
$\mathrm{delimit}(P) \mathbin{+\!\!+} R$ is entry $k$ of $P$. -/
theorem getD_delimit_append_odd {P R : List Bool} {k : ℕ} (hk : k < P.length) :
    (delimit P ++ R).getD (1 + 2 * k) false = P.getD k false := by
  induction P generalizing k with
  | nil => simp at hk
  | cons p P ih =>
    cases k with
    | zero => simp [delimit]
    | succ k =>
      rw [show 1 + 2 * (k + 1) = (1 + 2 * k) + 1 + 1 by ring]
      simp only [delimit, List.cons_append, List.getD_cons_succ, ih (by simpa using hk)]

/-- **Bits after a self-delimiting block.** Entry $2|P| + 1 + k$ of $\mathrm{delimit}(P)
\mathbin{+\!\!+} R$ is entry $k$ of $R$. -/
theorem getD_delimit_append_rest {P R : List Bool} {k : ℕ} :
    (delimit P ++ R).getD (2 * P.length + 1 + k) false = R.getD k false := by
  induction P with
  | nil => simp [delimit, add_comm]
  | cons p P ih =>
    rw [List.length_cons, show 2 * (P.length + 1) + 1 + k = (2 * P.length + 1 + k) + 1 + 1 by
      ring]
    simp only [delimit, List.cons_append, List.getD_cons_succ, ih]

/-- **Parsing one block of a represented list.** If a span $f$ of $x$ represents
$\mathrm{delimit}(P) \mathbin{+\!\!+} R$, then the block scan returns $|P|$, the payload span
represents $P$, and the rest span represents $R$. -/
theorem Represents.delimit_append {x : List Bool} {f : Span} {P R : List Bool}
    (h : Represents x f (delimit P ++ R)) :
    blockLen? x f = some P.length ∧ Represents x (payload x f) P ∧
      Represents x (rest x f) R := by
  have hb : blockLen? x f = some P.length := by rw [h.blockLen?_eq, undelimit_delimit]; rfl
  have hlen : f.len = 2 * P.length + 1 + R.length := by
    rw [h.len_eq, List.length_append, length_delimit]
  refine ⟨hb, ?_, ?_⟩
  · simp only [payload, hb]
    refine ⟨rfl, h.fits.sub (by norm_num) (by omega), fun k hk => ?_⟩
    rw [bit_sub, h.bit_eq _ (by simp; omega), getD_delimit_append_odd hk]
  · simp only [rest, hb]
    refine ⟨by simp only [Span.sub]; omega, h.fits.sub (by norm_num) (by omega), fun k hk => ?_⟩
    rw [bit_sub, one_mul, h.bit_eq _ (by simp; omega), getD_delimit_append_rest]

/-- **A successful block scan splits the list.** If $f$ represents $L$ and the block scan of $f$
succeeds, then $L = \mathrm{delimit}(P) \mathbin{+\!\!+} R$ for some $P$ and $R$. -/
theorem Represents.exists_of_isSome {x : List Bool} {f : Span} {L : List Bool}
    (h : Represents x f L) (hs : (blockLen? x f).isSome) :
    ∃ P R, L = delimit P ++ R := by
  rw [h.blockLen?_eq, Option.isSome_map] at hs
  obtain ⟨⟨P, R⟩, hPR⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨P, R, undelimit_eq_some_iff.mp hPR⟩

end Cslib.Complexity.USTCON
