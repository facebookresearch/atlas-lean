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
import CSLibExt.Computability.CookLevin

/-!
# Spans of a bitstring

A log-space algorithm cannot copy a field of its input to a work tape; it reads the input in
place. A `Span` names an arithmetic progression of input positions (start, stride, length), so a
self-delimiting block (`MetaMathlibExt.BitstringEncoding.delimit`) nested inside other blocks is
again a span, with the stride doubled at each level of nesting.

* `blockLen?`: the payload length of the self-delimiting block at the front of a span, found by
  a scan with one counter; `payload` and `rest` split a span at that block.
* `Represents x f L`: the span `f` of `x` fits `x` and holds the bits of the list `L`.
* `Represents.delimit_append`: if `f` represents `delimit P ++ R`, the scan returns `|P|`,
  `payload x f` represents `P` and `rest x f` represents `R`.
* `blocksFrom`, `blockCount`: iterated remainders of a span after self-delimiting blocks, and the
  number of blocks; `Represents.blockCount_eq` and `Represents.exists_blocks` relate them to
  concatenations of self-delimiting blocks.
* `Span.Fits`: all positions of a span are inside the input; `payload` and `rest` preserve it
  for every input, well formed or not.
-/

@[expose] public section

namespace Cslib.Complexity.BitstringSpan

open MetaMathlibExt.BitstringEncoding

/-- **Spans of a bitstring.** A span names the positions
$s, s + d, s + 2d, \dots, s + (\ell - 1) d$ of a bitstring, for a start $s$, a stride $d$ and a
length $\ell$; its $k$-th bit is the bit at position $s + d k$. -/
@[ext]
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

open Cslib.Complexity.BitstringSpan.Span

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
  unfold BitstringSpan.payload
  split
  · next k hk => exact h.sub (by norm_num) (by have := blockLen?_lt hk; omega)
  · exact h.sub (by norm_num) (by omega)

/-- **Rests fit.** If $f$ fits $x$, so does the rest span of $f$. -/
theorem Span.Fits.rest {x : List Bool} {f : Span} (h : f.Fits x) : (rest x f).Fits x := by
  unfold BitstringSpan.rest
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
  exact ⟨P, R, (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hPR⟩


/-! ### Lists of self-delimiting blocks -/

/-- **Iterated block remainders.** The span $g$, then the rest of $g$ after its first
self-delimiting block, then the rest of that, and so on: `blocksFrom x g j` is what is left of
$g$ after $j$ blocks. -/
def blocksFrom (x : List Bool) (g : Span) : ℕ → Span
  | 0 => g
  | j + 1 => rest x (blocksFrom x g j)

/-- **The block count search from an index.** With `fuel` steps left, returns the least
$i$ with $j \le i < j + \mathit{fuel}$ whose block remainder is empty, and $j + \mathit{fuel}$ if
there is none. -/
def blockCountAux (x : List Bool) (g : Span) : ℕ → ℕ → ℕ
  | 0, j => j
  | fuel + 1, j => if (blocksFrom x g j).len = 0 then j else blockCountAux x g fuel (j + 1)

/-- **Number of blocks of a span.** The least $j \le |g|$ such that the remainder of $g$ after
$j$ self-delimiting blocks is empty (and $|g|$ if there is none). -/
def blockCount (x : List Bool) (g : Span) : ℕ := blockCountAux x g g.len 0

/-- **Block remainders fit.** If $g$ fits $x$, so does every remainder of $g$ after $j$ blocks. -/
theorem Span.Fits.fits_blocksFrom {x : List Bool} {g : Span} (h : g.Fits x) (j : ℕ) :
    (blocksFrom x g j).Fits x := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.rest

/-- **Block remainders shrink.** If the remainder of $g$ after $j$ blocks is nonempty, its length
plus $j$ is at most $|g|$. -/
theorem len_blocksFrom_add_le (x : List Bool) (g : Span) (j : ℕ)
    (h : (blocksFrom x g j).len ≠ 0) : (blocksFrom x g j).len + j ≤ g.len := by
  induction j with
  | zero => simp [blocksFrom]
  | succ j ih =>
    have h1 := len_rest_lt h
    have h2 : (blocksFrom x g j).len ≠ 0 := by omega
    have := ih h2
    simp only [blocksFrom] at h1 ⊢
    omega

/-- **The block count search.** If $|g| \le \mathit{fuel} + j$, the search from $j$ returns some $m$
with $j \le m \le \mathit{fuel} + j$ such that the remainder after $m$ blocks is empty and the
remainders after $j, \dots, m - 1$ blocks are not. -/
theorem blockCountAux_spec (x : List Bool) (g : Span) :
    ∀ fuel j, g.len ≤ fuel + j →
      j ≤ blockCountAux x g fuel j ∧ blockCountAux x g fuel j ≤ fuel + j ∧
        (blocksFrom x g (blockCountAux x g fuel j)).len = 0 ∧
        ∀ i, j ≤ i → i < blockCountAux x g fuel j → (blocksFrom x g i).len ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro j hj
    refine ⟨le_rfl, by simp [blockCountAux], ?_,
      fun i h1 h2 => by simp [blockCountAux] at h2; omega⟩
    by_contra h
    have := len_blocksFrom_add_le x g j h
    simp only [blockCountAux] at h ⊢
    omega
  | succ fuel ih =>
    intro j hj
    by_cases h0 : (blocksFrom x g j).len = 0
    · have e : blockCountAux x g (fuel + 1) j = j := by simp [blockCountAux, h0]
      rw [e]
      exact ⟨le_rfl, by omega, h0, fun i h1 h2 => by omega⟩
    · have e : blockCountAux x g (fuel + 1) j = blockCountAux x g fuel (j + 1) := by
        simp [blockCountAux, h0]
      rw [e]
      obtain ⟨h1, h2, h3, h4⟩ := ih (j + 1) (by omega)
      refine ⟨by omega, by omega, h3, fun i hi1 hi2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
      · exact h0
      · exact h4 i hi1 hi2

/-- **The block count.** The remainder after `blockCount x g` blocks is empty, every earlier
remainder is not, and `blockCount x g ≤ |g|`. -/
theorem blockCount_spec (x : List Bool) (g : Span) :
    (blocksFrom x g (blockCount x g)).len = 0 ∧
      (∀ i < blockCount x g, (blocksFrom x g i).len ≠ 0) ∧ blockCount x g ≤ g.len := by
  obtain ⟨-, h2, h3, h4⟩ := blockCountAux_spec x g g.len 0 (by omega)
  exact ⟨h3, fun i hi => h4 i (Nat.zero_le _) hi, by unfold blockCount; omega⟩

/-! ### Represented block lists -/

private theorem Represents.represents_blocksFrom {x : List Bool} {g : Span} {Ps : List (List Bool)}
    (h : Represents x g (Ps.map delimit).flatten) :
    ∀ j ≤ Ps.length, Represents x (blocksFrom x g j) ((Ps.drop j).map delimit).flatten := by
  intro j
  induction j with
  | zero => intro _; simpa [blocksFrom] using h
  | succ j ih =>
    intro hj
    have h' := ih (by omega)
    rw [List.drop_eq_getElem_cons (by omega), List.map_cons, List.flatten_cons] at h'
    exact h'.delimit_append.2.2

/-- **Blocks of a block list.** If $g$ represents the concatenation of $\mathrm{delimit}(P_0),
\dots, \mathrm{delimit}(P_{m-1})$ and $j < m$, the block scan of the remainder after $j$ blocks
returns $|P_j|$ and its payload span represents $P_j$. -/
theorem Represents.block_blocksFrom {x : List Bool} {g : Span} {Ps : List (List Bool)}
    (h : Represents x g (Ps.map delimit).flatten) (j : ℕ) (hj : j < Ps.length) :
    blockLen? x (blocksFrom x g j) = some Ps[j].length ∧
      Represents x (payload x (blocksFrom x g j)) Ps[j] := by
  have h' := h.represents_blocksFrom j hj.le
  rw [List.drop_eq_getElem_cons hj, List.map_cons, List.flatten_cons] at h'
  exact ⟨h'.delimit_append.1, h'.delimit_append.2.1⟩

/-- **Counting the blocks of a block list.** If $g$ represents the concatenation of $m$
self-delimiting blocks, the block count of $g$ is $m$. -/
theorem Represents.blockCount_eq {x : List Bool} {g : Span} {Ps : List (List Bool)}
    (h : Represents x g (Ps.map delimit).flatten) : blockCount x g = Ps.length := by
  obtain ⟨h1, h2, -⟩ := blockCount_spec x g
  have hlen : ∀ j ≤ Ps.length, ((blocksFrom x g j).len = 0 ↔ j = Ps.length) := by
    intro j hj
    rw [(h.represents_blocksFrom j hj).len_eq]
    constructor
    · intro h0
      by_contra hne
      have : 0 < ((Ps.drop j).map delimit).flatten.length := by
        rw [List.drop_eq_getElem_cons (l := Ps) (i := j) (by omega)]
        simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
        omega
      omega
    · rintro rfl; simp
  rcases lt_trichotomy (blockCount x g) Ps.length with hlt | heq | hgt
  · exact absurd ((hlen _ hlt.le).mp h1) hlt.ne
  · exact heq
  · exact absurd ((hlen _ le_rfl).mpr rfl) (h2 _ hgt)

/-- **Parsing successful block scans.** If $g$ represents $L$ and, for every $i < m$, the block scan
of the remainder after $i$ blocks and that of its payload succeed, then $L$ starts with the
concatenation of $m$ self-delimiting blocks $\mathrm{delimit}(P_i)$, each $P_i$ starting with a
self-delimiting block, and the remainder after $m$ blocks represents the rest of $L$. -/
theorem Represents.exists_blocks {x : List Bool} {g : Span} {L : List Bool}
    (h : Represents x g L) (m : ℕ)
    (hok : ∀ i < m, (blockLen? x (blocksFrom x g i)).isSome ∧
      (blockLen? x (payload x (blocksFrom x g i))).isSome) :
    ∃ Ps : List (List Bool), (∀ P ∈ Ps, (undelimit P).isSome) ∧
      ∃ Lm, L = (Ps.map delimit).flatten ++ Lm ∧ Represents x (blocksFrom x g m) Lm := by
  induction m with
  | zero => exact ⟨[], by simp, L, by simp, h⟩
  | succ m ih =>
    obtain ⟨Ps, hPs, Lm, hL, hm⟩ := ih fun i hi => hok i (by omega)
    obtain ⟨P, R, rfl⟩ := hm.exists_of_isSome (hok m (by omega)).1
    obtain ⟨-, hP, hR⟩ := hm.delimit_append
    obtain ⟨P1, R1, hP1⟩ := hP.exists_of_isSome (hok m (by omega)).2
    refine ⟨Ps ++ [P], ?_, R, by simp [hL], hR⟩
    intro Q hQ
    rcases List.mem_append.mp hQ with hQ | hQ
    · exact hPs Q hQ
    · rw [List.mem_singleton.mp hQ, hP1, undelimit_delimit]; rfl

end Cslib.Complexity.BitstringSpan
