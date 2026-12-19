/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Sigma

/-! # Bit descriptions of nondeterministically reachable work configurations -/

public section

namespace Turing.MultiTapeNTM

open scoped BigOperators

variable {k s : ℕ} {Γ Q : Type*} {M : MultiTapeNTM k Γ Q} {x : List Γ}

private abbrev Core (x : List Γ) (Q : Type*) (k : ℕ) := Fin (x.length + 2) × Storage Γ Q k

-- A path may allocate its budget differently from every other path. Record its tape widths,
-- the origin and head offsets, and just the letters in the concatenated visited intervals.
private abbrev Widths (k s : ℕ) := {w : Fin k → Fin (s + 1) // ∑ i, (w i).val ≤ s}

private abbrev Slots (Γ : Type*) {k s : ℕ} (w : Widths k s) :=
  (i : Fin k) → Fin (w.val i).val → Option Γ

private abbrev Description (x : List Γ) (Q : Type*) (k s : ℕ) :=
  Fin (x.length + 2) × Option Q × (Fin k → Fin (s + 1)) × (Fin k → Fin (s + 1)) ×
    (Σ w : Widths k s, Slots Γ w)

private def unpack (d : Description x Q k s) : Core x Q k :=
  let (inputHead, q, origin, head, ⟨w, cells⟩) := d
  (inputHead, ⟨q, fun i z =>
    let j := z + (origin i : ℤ)
    if h : 0 ≤ j ∧ j < ((w.val i).val : ℤ) then cells i ⟨j.toNat, by omega⟩ else none,
    fun i => (head i : ℤ) - (origin i : ℤ)⟩)

private abbrev visits (p : M.ComputationPath x) (i : Fin k) :=
  RunPath.visitedByTapeHead p.toRunPath i

private theorem radial (p : M.ComputationPath x) (i : Fin k) {z : ℤ} (hz : z ∈ visits p i) :
    Finset.uIcc 0 z ⊆ visits p i := by
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hz
  have h := (RunPath.uIcc_workTapePos_subset_visitedByTapeHead (p.toRunPath.take n) i).trans
    (RunPath.visitedByTapeHead_take_subset p.toRunPath n i)
  simpa [p.head_eq, Cfg.init] using h

private theorem tape_interval (p : M.ComputationPath x) (hs : p.space ≤ s) (i : Fin k) :
    ∃ d : Fin (s + 1), ∀ z ∈ visits p i, 0 ≤ z + (d : ℤ) ∧
      z + (d : ℤ) < (p.spaceUsedByTape i : ℤ) := by
  classical
  let V := visits p i
  have h0 : (0 : ℤ) ∈ V := by
    apply (RunPath.mem_visitedByTapeHead p.toRunPath).mpr
    exact ⟨_, RelSeries.head_mem _, by rw [p.head_eq]; rfl⟩
  let lo := V.min' ⟨0, h0⟩
  have hlo : lo ∈ V := V.min'_mem _
  have hle : lo ≤ 0 := V.min'_le _ h0
  have bound (z : ℤ) (hz : z ∈ V) : 0 ≤ z - lo ∧ z - lo < (V.card : ℤ) := by
    have hmin := V.min'_le _ hz
    have hsub : Finset.Icc lo z ⊆ V := by
      intro a ha
      obtain ⟨hal, haz⟩ := Finset.mem_Icc.mp ha
      by_cases hsign : a ≤ 0
      · apply radial p i hlo
        rw [Finset.mem_uIcc]; omega
      · apply radial p i hz
        rw [Finset.mem_uIcc]; omega
    have hc := Finset.card_le_card hsub
    rw [Int.card_Icc] at hc
    exact ⟨sub_nonneg.mpr hmin, by omega⟩
  have hw : V.card ≤ s := (Finset.single_le_sum (f := p.spaceUsedByTape)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs
  have hdist := (bound 0 h0).2
  refine ⟨⟨(-lo).toNat, by omega⟩, fun z hz => ?_⟩
  have := bound z hz
  change 0 ≤ z + ((-lo).toNat : ℤ) ∧ z + ((-lo).toNat : ℤ) < (V.card : ℤ)
  omega

private theorem has_description (p : M.ComputationPath x) (hs : p.space ≤ s) :
    ∃ d : Description x Q k s, unpack d = p.last.core := by
  classical
  choose origin fit using tape_interval p hs
  let w : Widths k s := ⟨fun i => ⟨p.spaceUsedByTape i, by
    have := (Finset.single_le_sum (f := p.spaceUsedByTape) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hs
    omega⟩, hs⟩
  have hpos (i : Fin k) := fit i _ ((RunPath.mem_visitedByTapeHead p.toRunPath).mpr
    ⟨p.last, RelSeries.last_mem _, rfl⟩)
  let head (i : Fin k) : Fin (s + 1) := ⟨(p.last.workTapePos i + (origin i : ℤ)).toNat, by
    have := hpos i
    have := (w.val i).isLt
    change p.spaceUsedByTape i < s + 1 at this
    omega⟩
  let cells : Slots Γ w := fun i j => p.last.workTapes i ((j.val : ℤ) - (origin i : ℤ))
  refine ⟨(p.last.inputPos, p.last.state, origin, head, ⟨w, cells⟩), Prod.ext rfl ?_⟩
  apply Storage.ext
  · rfl
  · funext i z
    change (if h : 0 ≤ z + (origin i : ℤ) ∧ z + (origin i : ℤ) < (p.spaceUsedByTape i : ℤ) then
      p.last.workTapes i (((z + (origin i : ℤ)).toNat : ℤ) - (origin i : ℤ)) else none) =
      p.last.workTapes i z
    split <;> rename_i h
    · congr 1; omega
    · by_contra hn
      apply h (fit i z ?_)
      apply RunPath.mem_visitedByTapeHead_of_workTapes_ne p.toRunPath
      simpa [p.head_eq, Cfg.init, eq_comm] using hn
  · funext i
    change ((p.last.workTapePos i + (origin i : ℤ)).toNat : ℤ) - (origin i : ℤ) =
      p.last.workTapePos i
    have := (hpos i).1
    omega

private abbrev vertexBound (n q a k s : ℕ) := (n + 2) * (q + 1) * (s + 1) ^ (3 * k) * (a + 1) ^ s

private theorem card_description [Fintype Γ] [Fintype Q] : Fintype.card (Description x Q k s) ≤
    vertexBound x.length (Fintype.card Q) (Fintype.card Γ) k s := by
  classical
  let A := Fintype.card Γ + 1
  have hslots (w : Widths k s) : Fintype.card (Slots Γ w) ≤ A ^ s := by
    simp only [Slots, Fintype.card_pi, Fintype.card_option, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) w.property
  have hw : Fintype.card (Widths k s) ≤ (s + 1) ^ k := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_subtype_le (fun w : Fin k → Fin (s + 1) => ∑ i, (w i).val ≤ s)
  have hTotal : Fintype.card (Σ w : Widths k s, Slots Γ w) ≤ (s + 1) ^ k * A ^ s := by
    rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum (fun i _ => hslots i)).trans
      (by simpa using Nat.mul_le_mul_right (A ^ s) hw)
  simp only [Description, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
    Fintype.card_fun]
  calc _ ≤ (x.length + 2) * ((Fintype.card Q + 1) * ((s + 1) ^ k *
        ((s + 1) ^ k * ((s + 1) ^ k * A ^ s)))) := by gcongr
    _ = _ := by dsimp [vertexBound, A]; ring

/-- **Width of a bit description for a readable configuration.**
Fix a read-only input of length $n$, $q$ running states in addition to halt, $a$ work symbols
in addition to blank, $k$ work tapes and a joint budget of $s$ visited work cells. With
$\ell(z)=\lceil\log_2 z\rceil$ for $z\ge1$, the width is
$\ell(n+2)+\ell(q+1)+3k\ell(s+1)+s\ell(a+1)$. The two extra input positions are boundaries;
the three work-tape coordinates are interval width, origin offset and head offset.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.1, Claim 4.4(1) and the configuration-graph argument for Theorem
4.3, pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book bounds a fixed-input space-$S$ machine's configuration description by $cS$ bits and
hence its vertex count by $2^{cS}$, for a machine-dependent constant. The exact sum of
base-two ceiling logarithms for this readable core is defined here, not given in the book. -/
@[expose] def readableCoreBits (n q a k s : ℕ) : ℕ :=
  Nat.clog 2 (n + 2) + Nat.clog 2 (q + 1) + 3 * k * Nat.clog 2 (s + 1) + s * Nat.clog 2 (a + 1)

private theorem bound_le_codes (n q a k s : ℕ) :
    vertexBound n q a k s ≤ 2 ^ readableCoreBits n q a k s := by
  have h (z : ℕ) := Nat.le_pow_clog (b := 2) (by decide) z
  calc vertexBound n q a k s ≤ 2 ^ Nat.clog 2 (n + 2) * 2 ^ Nat.clog 2 (q + 1) *
      (2 ^ Nat.clog 2 (s + 1)) ^ (3 * k) * (2 ^ Nat.clog 2 (a + 1)) ^ s := by
        unfold vertexBound; gcongr <;> first | apply h | omega
    _ = _ := by unfold readableCoreBits; ring

private abbrev vertices (M : MultiTapeNTM k Γ Q) (x : List Γ) :=
  Set.range fun p : M.ComputationPath x => p.last.core

private noncomputable def pack (hs : M.RunsInSpace x s) (v : vertices M x) : Description x Q k s :=
  (has_description v.property.choose (hs v.property.choose)).choose

private theorem unpack_pack (hs : M.RunsInSpace x s) (v : vertices M x) : unpack (pack hs v) = v :=
  (has_description v.property.choose (hs v.property.choose)).choose_spec.trans
    v.property.choose_spec

/-- **A fixed-width bit encoder for all nondeterministically reachable cores.**
Fix a finite-state nondeterministic machine with $q$ running states, $a$ nonblank symbols, $k$
initially blank two-way work tapes with heads at the origin, and a read-only word of length $n$.
Each computation prefix visits at most $s$ work cells in total. A core records the state (halt
included), the input position (including both boundaries), and all work heads and tape contents,
but not the write-only output. Over all branches the reachable cores embed into bit strings of
width $\ell(n+2)+\ell(q+1)+3k\ell(s+1)+s\ell(a+1)$, for ceiling binary logarithm $\ell$.
The encoding may depend on choices of finite enumerations and witnesses; it is not a time bound.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.1, Claim 4.4(1) and the configuration-graph argument for Theorem
4.3, pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
Claim 4.4(1) covers configuration graphs of deterministic and nondeterministic machines and
bounds each configuration by $cS$ bits for a machine-dependent constant $c$. The exact width
`readableCoreBits` and dropping the write-only output are derived here. -/
noncomputable def reachableCoreCode [Fintype Γ] [Fintype Q] (hs : M.RunsInSpace x s) :
    (Set.range fun p : M.ComputationPath x => p.last.core) ↪
      BitVec (readableCoreBits x.length (Fintype.card Q) (Fintype.card Γ) k s) := by
  classical
  let e : vertices M x ↪ Description x Q k s := ⟨pack hs, fun v w h => Subtype.ext
    ((unpack_pack hs v).symm.trans ((congrArg unpack h).trans (unpack_pack hs w)))⟩
  exact e.trans ((Fintype.equivFin _).toEmbedding.trans
    ((Fin.castLEEmb (card_description.trans (bound_le_codes ..))).trans
      ⟨BitVec.ofFin, fun _ _ h => congrArg BitVec.toFin h⟩))

/-- **Counting readable configurations across all branches.**
For a nondeterministic machine with $q$ running states, $a$ nonblank symbols and $k$ two-way
work tapes initially blank with heads at zero, fix a read-only input of length $n$. If every
prefix visits at most $s$ work cells summed over tapes, there are at most
$(n+2)(q+1)(s+1)^{3k}(a+1)^s$ different reachable cores. These retain the input head (two
boundaries allowed), work heads, work contents and state, but discard the write-only output.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.1, Claim 4.4(1) and the configuration-graph argument for Theorem
4.3, pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book bounds a fixed-input space-$S$ machine's configuration description by $cS$ bits and
hence its vertex count by $2^{cS}$, for a machine-dependent constant. The factor
$(n+2)(q+1)(s+1)^{3k}(a+1)^s$ for readable cores across branches is proved here, not stated in
the text. -/
theorem encard_reachableCores_le [Fintype Γ] [Fintype Q] (hs : M.RunsInSpace x s) :
    (Set.range fun p : M.ComputationPath x => p.last.core).encard ≤
      ((x.length + 2) * (Fintype.card Q + 1) * (s + 1) ^ (3 * k) *
        (Fintype.card Γ + 1) ^ s : ℕ) := by
  classical
  calc (vertices M x).encard ≤ (Set.range (unpack (x := x) (Q := Q) (k := k) (s := s))).encard :=
        Set.encard_le_encard (by rintro _ ⟨p, rfl⟩; exact has_description p (hs p))
    _ ≤ (Set.univ : Set (Description x Q k s)).encard := by
        rw [← Set.image_univ]; apply Set.encard_image_le
    _ = Fintype.card (Description x Q k s) := by
        simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    _ ≤ _ := by exact_mod_cast (card_description (x := x) (Q := Q) (k := k) (s := s))

/-- **Linear description width when space covers the input index.**
Let $n,q,a,k,s$ denote input length, number of running states, number of nonblank tape symbols,
work-tape count and total visited-cell budget, respectively. Suppose $s\ge1$ and
$\lceil\log_2 n\rceil\le s$, taking this logarithm to be zero at $n=0$. With two input
boundaries, an extra halt state and an extra blank symbol, the readable-core width is at most
$(2+\lceil\log_2(q+1)\rceil+3k+\lceil\log_2(a+1)\rceil)s$ bits.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.1, Claim 4.4(1) and the configuration-graph argument for Theorem
4.3, pp. 77–78, and Remark 4.2, p. 76 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
Claim 4.4(1) covers configuration graphs of deterministic and nondeterministic machines and
gives the uniform bound of $2^{cS}$ vertices under the standing assumption $S(n)>\log n$
(Remark 4.2). The explicit coefficient and the exact hypotheses $s>0$ and
$\lceil\log_2 n\rceil\le s$ are derived here. -/
theorem readableCoreBits_le_linear (n q a k s : ℕ) (hs : 0 < s) (hn : Nat.clog 2 n ≤ s) :
    readableCoreBits n q a k s ≤ (2 + Nat.clog 2 (q + 1) + 3 * k + Nat.clog 2 (a + 1)) * s := by
  have hn' := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hn
  have htwo : 2 ≤ 2 ^ s := (show 2 ≤ 2 ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) hs)
  have hi : Nat.clog 2 (n + 2) ≤ 2 * s := by
    apply le_trans (b := s + 1) (Nat.clog_le_of_le_pow ?_) (by omega)
    rw [pow_succ]; omega
  have hh : Nat.clog 2 (s + 1) ≤ s := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have hq : Nat.clog 2 (q + 1) ≤ Nat.clog 2 (q + 1) * s := Nat.le_mul_of_pos_right _ hs
  unfold readableCoreBits
  calc _ ≤ 2 * s + Nat.clog 2 (q + 1) * s + 3 * k * s + s * Nat.clog 2 (a + 1) := by gcongr
    _ = _ := by ring

/-- **A uniform exponential bound on the reachable vertices.**
For a fixed nondeterministic machine with finitely many states and symbols and $k$ initially
blank two-way work tapes with heads at zero, one constant $c$ works for all read-only inputs.
On an input of length $n$, assume $s>0$, $\lceil\log_2 n\rceil\le s$ (logarithm zero at $n=0$),
and at most $s$ work cells visited in total on each computation prefix. There are at most
$2^{cs}$ distinct reachable configurations after dropping write-only output but retaining the
input head (with both boundary positions), work heads, work contents and control state.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.1, Claim 4.4(1) and the configuration-graph argument for Theorem
4.3, pp. 77–78, and Remark 4.2, p. 76 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
Claim 4.4(1) covers configuration graphs of deterministic and nondeterministic machines and
gives the uniform bound of $2^{cS}$ vertices under the standing assumption $S(n)>\log n$
(Remark 4.2). The exact hypotheses $s>0$ and $\lceil\log_2 n\rceil\le s$ (logarithm zero at
$n=0$), and dropping the write-only output, are derived here. -/
theorem exists_encard_reachableCores_le_pow [Finite Γ] [Finite Q] (M : MultiTapeNTM k Γ Q) :
    ∃ c : ℕ, ∀ (x : List Γ) (s : ℕ), 0 < s → Nat.clog 2 x.length ≤ s → M.RunsInSpace x s →
      (Set.range fun p : M.ComputationPath x => p.last.core).encard ≤ (2 ^ (c * s) : ℕ) := by
  let _ := Fintype.ofFinite Γ
  let _ := Fintype.ofFinite Q
  refine ⟨2 + Nat.clog 2 (Fintype.card Q + 1) + 3 * k + Nat.clog 2 (Fintype.card Γ + 1), ?_⟩
  intro x s hs hn hspace
  apply (encard_reachableCores_le hspace).trans
  exact_mod_cast (bound_le_codes ..).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (readableCoreBits_le_linear _ _ _ _ _ hs hn))

-- Core steps omit output, but they can be replayed on real configurations. In particular,
-- shortening a path preserves the endpoint core, not necessarily the output word.
private def coreStep (M : MultiTapeNTM k Γ Q) (x : List Γ) (u v : Core x Q k) :=
  ∃ a b : Cfg k Γ Q x, a.core = u ∧ b.core = v ∧ M.Step a b

private theorem project (p : M.RunPath x) :
    Relation.ReflTransGen (coreStep M x) p.head.core p.last.core := by
  induction p using RelSeries.inductionOn' with
  | singleton c => exact .refl
  | snoc p c h ih =>
    rw [RelSeries.head_snoc, RelSeries.last_snoc]
    exact ih.tail ⟨p.last, c, rfl, rfl, h⟩

private theorem replay {c : Cfg k Γ Q x} {v} (h : coreStep M x c.core v) :
    ∃ c', M.Step c c' ∧ c'.core = v := by
  obtain ⟨⟨qa, ia, ta, ha, oa⟩, b, he, rfl, hstep⟩ := h
  obtain ⟨qc, ic, tc, hc, oc⟩ := c
  obtain ⟨rfl, rfl, rfl, rfl⟩ : ia = ic ∧ qa = qc ∧ ta = tc ∧ ha = hc := by
    simpa only [Cfg.core, Cfg.storage, Prod.mk.injEq, Storage.mk.injEq] using he
  cases qa with
  | none =>
    obtain rfl := (step_of_halt (by rfl)).mp hstep
    exact ⟨_, (step_of_halt (by rfl)).mpr rfl, rfl⟩
  | some q =>
    obtain ⟨a, ha, rfl⟩ := hstep
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

private theorem lift_steps {u v t} (h : Relation.RelatesInSteps (coreStep M x) u v t) :
    ∀ p : M.ComputationPath x, p.last.core = u →
      ∃ q : M.ComputationPath x, q.last.core = v ∧ q.time = p.time + t := by
  induction h with
  | refl => exact fun p hp => ⟨p, hp, rfl⟩
  | tail _ _ _ _ h ih =>
    intro p hp
    obtain ⟨q, hq, hlen⟩ := ih p hp
    obtain ⟨c, hc, he⟩ := replay (hq ▸ h)
    let q' : M.ComputationPath x := ⟨q.toRunPath.snoc c hc, by simp [q.head_eq]⟩
    refine ⟨q', ?_, ?_⟩
    · change (q.toRunPath.snoc c hc).last.core = _
      rwa [RelSeries.last_snoc]
    · change q.time + 1 = p.time + (_ + 1)
      omega

/-- **Short paths to reachable readable cores.**
Fix a nondeterministic machine with $q$ running states, $a$ nonblank symbols and $k$ two-way work
tapes, all initially blank with heads at zero. On a fixed read-only input of length $n$, suppose
every computation prefix visits at most $s$ work cells in total. Each computation can be replaced
by one reaching the same state (including halt), input position (including both boundaries), work
contents and work heads in strictly fewer than $(n+2)(q+1)(s+1)^{3k}(a+1)^s$ steps. No equality
of write-only output is asserted, nor any bound on the duration of arbitrary branches.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.1, Claim 4.4(1) and the configuration-graph argument for Theorem
4.3, pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book bounds a fixed-input space-$S$ machine's configuration description by $cS$ bits and
hence its vertex count by $2^{cS}$, for a machine-dependent constant. The text uses
reachability in the configuration graph; the strict numerical bound on a path to any reachable
readable core is proved here without preserving output. -/
theorem exists_short_path_same_core [Fintype Γ] [Fintype Q] (hs : M.RunsInSpace x s)
    (p : M.ComputationPath x) : ∃ q : M.ComputationPath x, q.last.core = p.last.core ∧
      q.time < (x.length + 2) * (Fintype.card Q + 1) * (s + 1) ^ (3 * k) *
        (Fintype.card Γ + 1) ^ s := by
  let init : M.ComputationPath x := ⟨RelSeries.singleton _ (M.initCfg x), rfl⟩
  have hp : Relation.ReflTransGen (coreStep M x) init.last.core p.last.core := by
    change Relation.ReflTransGen (coreStep M x) (M.initCfg x).core p.last.core
    simpa only [p.head_eq] using project p.toRunPath
  have sub : {v | Relation.ReflTransGen (coreStep M x) init.last.core v} ⊆ vertices M x := by
    intro v hv
    obtain ⟨_, ht⟩ := hv.relatesInSteps
    obtain ⟨q, hq, -⟩ := lift_steps ht init rfl
    exact ⟨q, hq⟩
  obtain ⟨t, ht, hb⟩ := hp.relatesInSteps_lt_encard
  obtain ⟨q, he, hlen⟩ := lift_steps ht init rfl
  refine ⟨q, he, ?_⟩
  have he' : q.time = t := by simpa only [show init.time = 0 from rfl, Nat.zero_add] using hlen
  rw [he']
  exact_mod_cast hb.trans_le ((Set.encard_le_encard sub).trans (encard_reachableCores_le hs))

end Turing.MultiTapeNTM
