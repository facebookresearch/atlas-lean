/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.Ring.Parity

/-!
# Canonical splittings of Lucas intervals

For $n \ge 3$, the canonical splitting of $\Lambda_n$ tiles the interval by adjacent translates
of $\Lambda_3$, $\Lambda_4$ and $\Lambda_5$. We check the endpoints of the three translated pieces
in the recursion and join their tilings. For $n \ge 0$, the codes of $\Lambda_{2n+4}$ and
$\Lambda_{2n+5}$ are the $n$-fold iterates of $3 \mapsto 5$, $4 \mapsto 434$, $5 \mapsto 545$
applied to the one-letter words $4$ and $5$, respectively.

For $n \ge 2$, the canonical splittings of $\Lambda_{2n-1}$ and $\Lambda_{2n}$ together tile
$[L_{2n-1}+1, L_{2n+1}]$ with the same three kinds of pieces. For $n \ge 0$, the code of
$\Lambda_{2n+3} \cup \Lambda_{2n+4}$ is $\delta(h^n(b))$: decorating after a step of $h$ gives
the same word as applying the Lucas coding substitution to the decorated word.

The first translate of $\Lambda_7$ is $\Lambda_5 + L_6$, as in Theorem 3(A)(a), rather than
$\Lambda_5 + L_5$ as printed in the example in Section 4.

## References

- F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24,
  Theorem 4, pp. 10–11, and Theorem 3 (for the splitting recursion).
  https://math.colgate.edu/~integers/y24/y24.pdf#page=10
- The same article, Theorem 5, p. 11, for the adjacent pair of Lucas intervals and the
  commutation of the two word morphisms with the decoration.
  https://math.colgate.edu/~integers/y24/y24.pdf#page=11
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Left end of a Lucas interval.** Let $L_0 = 2$, $L_1 = 1$, $L_{j+2} = L_{j+1} + L_j$ be the
Lucas numbers, and let the Lucas intervals be $\Lambda_{2n} = [L_{2n}, L_{2n+1}]$ and
$\Lambda_{2n+1} = [L_{2n+1} + 1, L_{2n+2} - 1]$. The left end of $\Lambda_m$ is $L_m$ when $m$
is even and $L_m + 1$ when $m$ is odd.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 3 (Lucas intervals). -/
def lucasIntervalLo (m : ℕ) : ℕ := if Even m then lucasNumber m else lucasNumber m + 1

/-- **Right end of a Lucas interval.** Let $L_0 = 2$, $L_1 = 1$, $L_{j+2} = L_{j+1} + L_j$ be the
Lucas numbers, and let the Lucas intervals be $\Lambda_{2n} = [L_{2n}, L_{2n+1}]$ and
$\Lambda_{2n+1} = [L_{2n+1} + 1, L_{2n+2} - 1]$. The right end of $\Lambda_m$ is $L_{m+1}$ when
$m$ is even and $L_{m+1} - 1$ when $m$ is odd.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 3 (Lucas intervals). -/
def lucasIntervalHi (m : ℕ) : ℕ := if Even m then lucasNumber (m + 1) else lucasNumber (m + 1) - 1

/-- **Endpoints of the Lucas interval $\Lambda_3$.** The Lucas interval $\Lambda_3$ has left end
$5$ and right end $6$, that is, $\Lambda_3 = [5, 6]$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 3. -/
theorem lucasInterval_three : lucasIntervalLo 3 = 5 ∧ lucasIntervalHi 3 = 6 := by
  have hlo : lucasNumber 3 = 4 := lucasNumber_add_one_eq_fib_add_fib 2
  have hhi : lucasNumber 4 = 7 := lucasNumber_add_one_eq_fib_add_fib 3
  simp only [lucasIntervalLo, lucasIntervalHi, ite_eq_right
    (by decide : ¬Even (3 : ℕ)), hlo, hhi]
  decide

/-- **Endpoints of the Lucas interval $\Lambda_4$.** The Lucas interval $\Lambda_4$ has left end
$7$ and right end $11$, that is, $\Lambda_4 = [7, 11]$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 3. -/
theorem lucasInterval_four : lucasIntervalLo 4 = 7 ∧ lucasIntervalHi 4 = 11 := by
  have hlo : lucasNumber 4 = 7 := lucasNumber_add_one_eq_fib_add_fib 3
  have hhi : lucasNumber 5 = 11 := lucasNumber_add_one_eq_fib_add_fib 4
  simp only [lucasIntervalLo, lucasIntervalHi, ite_eq_left
    (by decide : Even (4 : ℕ)), hlo, hhi]
  decide

/-- **Endpoints of the Lucas interval $\Lambda_5$.** The Lucas interval $\Lambda_5$ has left end
$12$ and right end $17$, that is, $\Lambda_5 = [12, 17]$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 3. -/
theorem lucasInterval_five : lucasIntervalLo 5 = 12 ∧ lucasIntervalHi 5 = 17 := by
  have hlo : lucasNumber 5 = 11 := lucasNumber_add_one_eq_fib_add_fib 4
  have hhi : lucasNumber 6 = 18 := lucasNumber_add_one_eq_fib_add_fib 5
  simp only [lucasIntervalLo, lucasIntervalHi, ite_eq_right
    (by decide : ¬Even (5 : ℕ)), hlo, hhi]
  decide

/-- **Lucas tilings.** Write $\Lambda_k = [\ell_k, h_k]$ for the Lucas interval with left end
$\ell_k$ and right end $h_k$. For natural numbers $a$, $b$ and a list $P$ of pairs $(k, t)$ of
natural numbers, $P$ is a Lucas tiling of $[a, b]$ when the translated Lucas intervals
$\Lambda_k + t$, $(k, t) \in P$, taken in the order of $P$, are adjacent and their union is
$[a, b]$. Precisely, it is defined by recursion on $P$: the empty list is a Lucas tiling of
$[a, b]$ exactly when $a = b + 1$, and the list consisting of $(k, t)$ followed by $P$ is a Lucas
tiling of $[a, b]$ exactly when $\ell_k + t = a$ and $P$ is a Lucas tiling of $[h_k + t + 1, b]$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 4 ("a union of adjacent translations" of Lucas intervals). -/
def IsLucasTiling : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | a, b, [] => a = b + 1
  | a, b, p :: P =>
    lucasIntervalLo p.1 + p.2 = a ∧ IsLucasTiling (lucasIntervalHi p.1 + p.2 + 1) b P

/-- **Lucas tilings by the empty list.** For all natural numbers $a$ and $b$, the empty list is a
Lucas tiling of $[a, b]$ if and only if $a = b + 1$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 4. -/
theorem isLucasTiling_nil (a b : ℕ) : IsLucasTiling a b [] ↔ a = b + 1 := Iff.rfl

/-- **Lucas tilings of a list with a first interval.** Write $\Lambda_k = [\ell_k, h_k]$ for the
Lucas interval with left end $\ell_k$ and right end $h_k$. For all natural numbers $a$, $b$, $k$,
$t$ and every list $P$ of pairs of natural numbers, the list consisting of $(k, t)$ followed by
$P$ is a Lucas tiling of $[a, b]$ if and only if $\ell_k + t = a$ and $P$ is a Lucas tiling of
$[h_k + t + 1, b]$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 4. -/
theorem isLucasTiling_cons (a b : ℕ) (p : ℕ × ℕ) (P : List (ℕ × ℕ)) :
    IsLucasTiling a b (p :: P) ↔
      lucasIntervalLo p.1 + p.2 = a ∧ IsLucasTiling (lucasIntervalHi p.1 + p.2 + 1) b P :=
  Iff.rfl

/-- **Canonical splitting of a Lucas interval.** Let $L_j$ be the $j$-th Lucas number
($L_0 = 2$, $L_1 = 1$, $L_{j+2} = L_{j+1} + L_j$). For a natural number $m$, the canonical
splitting of the Lucas interval $\Lambda_m$ is the list of pairs $(k, t)$ of natural numbers
defined by recursion on $m$: for $m \le 5$ it is the one-pair list $[(m, 0)]$, and for $m \ge 6$
it is the concatenation, in this order, of the canonical splitting of $\Lambda_{m-2}$ with
$L_{m-1}$ added to the second coordinate of each pair, the canonical splitting of
$\Lambda_{m-3}$ with $L_m$ added to the second coordinate of each pair, and the canonical
splitting of $\Lambda_{m-2}$ with $L_m$ added to the second coordinate of each pair.

Here $\Lambda_{2n} = [L_{2n}, L_{2n+1}]$ and $\Lambda_{2n+1} = [L_{2n+1} + 1, L_{2n+2} - 1]$, and a
pair $(k, t)$ stands for the translate $\Lambda_k + t$. The recursion follows the second
Recursive Structure Theorem
$\Lambda_m = (\Lambda_{m-2} + L_{m-1}) \cup (\Lambda_{m-3} + L_m) \cup (\Lambda_{m-2} + L_m)$
(the paper's splittings of $\Lambda_6, \Lambda_7, \Lambda_8$, "continuing in this fashion").
That for $m \ge 3$ the result splits $\Lambda_m$ into adjacent translates of $\Lambda_3$,
$\Lambda_4$ and $\Lambda_5$ is the paper's Theorem 4. Only $m \ge 3$ is used.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 4 (canonical splitting). -/
def canonicalLucasSplitting : ℕ → List (ℕ × ℕ)
  | m + 6 =>
      (canonicalLucasSplitting (m + 4)).map (fun p => (p.1, p.2 + lucasNumber (m + 5))) ++
        (canonicalLucasSplitting (m + 3)).map (fun p => (p.1, p.2 + lucasNumber (m + 6))) ++
        (canonicalLucasSplitting (m + 4)).map (fun p => (p.1, p.2 + lucasNumber (m + 6)))
  | m => [(m, 0)]

/-- **Canonical splitting of a short Lucas interval.** For every natural number $m < 6$, the
canonical splitting of the Lucas interval $\Lambda_m$ is the one-pair list $[(m, 0)]$, that is,
$\Lambda_m$ itself.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 4. -/
theorem canonicalLucasSplitting_of_lt_six (m : ℕ) (hm : m < 6) :
    canonicalLucasSplitting m = [(m, 0)] := by
  rcases m with _ | _ | _ | _ | _ | _ | m <;> first | rfl | omega

/-- **Recursion for the canonical splitting.** For every natural number $m$, the canonical
splitting of the Lucas interval $\Lambda_{m+6}$ is the concatenation, in this order, of the
canonical splitting of $\Lambda_{m+4}$ with $L_{m+5}$ added to the second coordinate of each
pair, the canonical splitting of $\Lambda_{m+3}$ with $L_{m+6}$ added to the second coordinate of
each pair, and the canonical splitting of $\Lambda_{m+4}$ with $L_{m+6}$ added to the second
coordinate of each pair, where $L_j$ is the $j$-th Lucas number.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 4. -/
theorem canonicalLucasSplitting_add_six (m : ℕ) :
    canonicalLucasSplitting (m + 6) =
      (canonicalLucasSplitting (m + 4)).map (fun p => (p.1, p.2 + lucasNumber (m + 5))) ++
        (canonicalLucasSplitting (m + 3)).map (fun p => (p.1, p.2 + lucasNumber (m + 6))) ++
        (canonicalLucasSplitting (m + 4)).map (fun p => (p.1, p.2 + lucasNumber (m + 6))) := by
  rw [canonicalLucasSplitting]

/-- **Canonical splitting of the sixth Lucas interval.** The canonical splitting of the Lucas
interval $\Lambda_6$ is the list $[(4, 11), (3, 18), (4, 18)]$.

The pairs stand for the translates $\Lambda_4 + L_5$, $\Lambda_3 + L_6$ and $\Lambda_4 + L_6$,
where $L_5 = 11$ and $L_6 = 18$ are Lucas numbers.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 4. -/
theorem canonicalLucasSplitting_six :
    canonicalLucasSplitting 6 = [(4, 11), (3, 18), (4, 18)] := by
  have h₅ : lucasNumber 5 = 11 := lucasNumber_add_one_eq_fib_add_fib 4
  have h₆ : lucasNumber 6 = 18 := lucasNumber_add_one_eq_fib_add_fib 5
  rw [show 6 = 0 + 6 by rfl, canonicalLucasSplitting_add_six,
    canonicalLucasSplitting_of_lt_six _ (by decide),
    canonicalLucasSplitting_of_lt_six _ (by decide), h₅, h₆]
  rfl

private theorem IsLucasTiling.map_add {a b : ℕ} {P : List (ℕ × ℕ)}
    (h : IsLucasTiling a b P) (t : ℕ) :
    IsLucasTiling (a + t) (b + t) (P.map fun p ↦ (p.1, p.2 + t)) := by
  induction P generalizing a with
  | nil =>
    have h₀ := (isLucasTiling_nil a b).mp h
    rw [List.map_nil, isLucasTiling_nil]
    omega
  | cons p P ih =>
    obtain ⟨hlo, htail⟩ := (isLucasTiling_cons a b p P).mp h
    rw [List.map_cons, isLucasTiling_cons]
    refine ⟨?_, ?_⟩
    · change lucasIntervalLo p.1 + (p.2 + t) = a + t
      omega
    · change IsLucasTiling (lucasIntervalHi p.1 + (p.2 + t) + 1) (b + t) _
      rw [show lucasIntervalHi p.1 + (p.2 + t) + 1 = (lucasIntervalHi p.1 + p.2 + 1) + t
        by omega]
      exact ih htail

private theorem IsLucasTiling.append {a b c : ℕ} {P Q : List (ℕ × ℕ)}
    (hP : IsLucasTiling a b P) (hQ : IsLucasTiling (b + 1) c Q) :
    IsLucasTiling a c (P ++ Q) := by
  induction P generalizing a with
  | nil => simpa only [List.nil_append, (isLucasTiling_nil a b).mp hP] using hQ
  | cons p P ih =>
    obtain ⟨hlo, htail⟩ := (isLucasTiling_cons a b p P).mp hP
    exact (isLucasTiling_cons a c p (P ++ Q)).mpr ⟨hlo, ih htail⟩

-- The outside endpoints and the two joins of the three translated intervals.
private theorem lucasInterval_split_endpoints (m : ℕ) :
    lucasIntervalLo (m + 4) + lucasNumber (m + 5) = lucasIntervalLo (m + 6) ∧
    lucasIntervalHi (m + 4) + lucasNumber (m + 5) + 1 =
      lucasIntervalLo (m + 3) + lucasNumber (m + 6) ∧
    lucasIntervalHi (m + 3) + lucasNumber (m + 6) + 1 =
      lucasIntervalLo (m + 4) + lucasNumber (m + 6) ∧
    lucasIntervalHi (m + 4) + lucasNumber (m + 6) = lucasIntervalHi (m + 6) := by
  have hpos (k : ℕ) : 0 < lucasNumber (k + 1) := by
    rw [lucasNumber_add_one_eq_fib_add_fib]
    exact Nat.add_pos_right _ (Nat.fib_pos.mpr (by omega))
  have h₄ := hpos (m + 3)
  have h₅ := hpos (m + 4)
  have h₇ := hpos (m + 6)
  have hL₅ := lucasNumber_add_two (m + 3)
  have hL₆ := lucasNumber_add_two (m + 4)
  have hL₇ := lucasNumber_add_two (m + 5)
  have he₃ : (m + 3) % 2 = 0 ↔ ¬ (m % 2 = 0) := by omega
  have he₄ : (m + 4) % 2 = 0 ↔ m % 2 = 0 := by omega
  have he₆ : (m + 6) % 2 = 0 ↔ m % 2 = 0 := by omega
  simp only [lucasIntervalLo, lucasIntervalHi, Nat.even_iff, he₃, he₄, he₆]
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₄ h₅ h₇ hL₅ hL₆ hL₇ ⊢
  by_cases h : m % 2 = 0
  · simp only [h, not_true_eq_false, ite_true, ite_false]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · simp only [h, not_false_eq_true, ite_true, ite_false]
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem canonicalLucasSplitting_tiling {n : ℕ} (hn : 3 ≤ n) :
    (∀ p ∈ canonicalLucasSplitting n, p.1 = 3 ∨ p.1 = 4 ∨ p.1 = 5) ∧
      IsLucasTiling (lucasIntervalLo n) (lucasIntervalHi n) (canonicalLucasSplitting n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn' : n < 6
    · rw [canonicalLucasSplitting_of_lt_six n hn']
      refine ⟨?_, ?_⟩
      · intro p hp
        rw [List.mem_singleton] at hp
        subst p
        omega
      · rw [isLucasTiling_cons, isLucasTiling_nil]
        simp only [Nat.add_zero, and_self]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 6 := ⟨n - 6, by omega⟩
    have h₃ := ih (m + 3) (by omega) (by omega)
    have h₄ := ih (m + 4) (by omega) (by omega)
    rw [canonicalLucasSplitting_add_six, List.append_assoc]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_map] at hp
      rcases hp with ⟨p, hp, rfl⟩ | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact h₄.1 p hp
      · exact h₃.1 p hp
      · exact h₄.1 p hp
    · obtain ⟨hstart, hleft, hright, hend⟩ := lucasInterval_split_endpoints m
      rw [← hstart, ← hend]
      refine (h₄.2.map_add (lucasNumber (m + 5))).append ?_
      rw [hleft]
      refine (h₃.2.map_add (lucasNumber (m + 6))).append ?_
      rw [hright]
      exact h₄.2.map_add (lucasNumber (m + 6))

private abbrev code (m : ℕ) : List ℕ := (canonicalLucasSplitting m).map Prod.fst

private abbrev kappa : List ℕ → List ℕ :=
  List.flatMap (fun x ↦ if x = 3 then [5] else if x = 4 then [4, 3, 4] else [5, 4, 5])

local notation "κ" => kappa

private theorem canonicalLucasSplitting_code_add_six (m : ℕ) :
    code (m + 6) = code (m + 4) ++ code (m + 3) ++ code (m + 4) := by
  simp only [code, canonicalLucasSplitting_add_six m, List.map_append, List.map_map,
    Function.comp_def]

-- Include the preceding odd interval, so all three words advance together.
private theorem canonicalLucasSplitting_code (n : ℕ) :
    code (2 * n + 3) = κ^[n] [3] ∧ code (2 * n + 4) = κ^[n] [4] ∧
    code (2 * n + 5) = κ^[n] [5] := by
  have hκ : Function.Semiconj₂ κ List.append List.append := by
    intro u v
    exact List.flatMap_append
  induction n with
  | zero =>
    simp only [code, Nat.mul_zero, Nat.zero_add,
      canonicalLucasSplitting_of_lt_six 3 (by decide),
      canonicalLucasSplitting_of_lt_six 4 (by decide),
      canonicalLucasSplitting_of_lt_six 5 (by decide)]
    exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h₃, h₄, h₅⟩ := ih
    have happ (u v : List ℕ) : κ^[n] (u ++ v) = κ^[n] u ++ κ^[n] v := hκ.iterate n u v
    refine ⟨?_, ?_, ?_⟩
    · rw [show 2 * (n + 1) + 3 = 2 * n + 5 by omega, h₅,
        Function.iterate_succ_apply, show κ [3] = [5] by decide]
    · rw [show 2 * (n + 1) + 4 = 2 * n + 6 by omega, canonicalLucasSplitting_code_add_six,
        h₄, h₃, Function.iterate_succ_apply,
        show κ [4] = [4] ++ [3] ++ [4] by decide, happ _ _, happ _ _]
    · rw [show 2 * (n + 1) + 5 = (2 * n + 1) + 6 by omega,
        canonicalLucasSplitting_code_add_six,
        show 2 * n + 1 + 4 = 2 * n + 5 by omega, show 2 * n + 1 + 3 = 2 * n + 4 by omega,
        h₅, h₄, Function.iterate_succ_apply, show κ [5] = [5] ++ [4] ++ [5] by decide,
        happ _ _, happ _ _]

/-- **Dekking's Theorem 4: the coding of the canonical splittings of Lucas intervals.** Write
$\Lambda_m = [\ell_m, h_m]$ for the Lucas interval with left end $\ell_m$ and right end $h_m$. For
every $n \ge 3$, every pair $(k, t)$ in the canonical splitting of $\Lambda_n$ has
$k \in \{3, 4, 5\}$, and the canonical splitting of $\Lambda_n$ is a Lucas tiling of
$[\ell_n, h_n]$. Let $\kappa$ be the map on finite words of natural numbers that replaces each
letter $3$ by the word $5$, each letter $4$ by $434$ and every other letter by $545$, and let
$C(\Lambda_m)$ be the word formed by the first components $k$ of the pairs $(k, t)$ of the
canonical splitting of $\Lambda_m$, in order. Then for every $n \ge 0$,
$C(\Lambda_{2n+4}) = \kappa^n(4)$ and $C(\Lambda_{2n+5}) = \kappa^n(5)$, where $\kappa^n$ is the
$n$-fold iterate of $\kappa$ applied to the one-letter word.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 4 (`integers-2024-A24-thm-4`). -/
public theorem lucasInterval_canonical_splitting_coding :
    (∀ n : ℕ, 3 ≤ n →
      (∀ p ∈ canonicalLucasSplitting n, p.1 = 3 ∨ p.1 = 4 ∨ p.1 = 5) ∧
        IsLucasTiling (lucasIntervalLo n) (lucasIntervalHi n) (canonicalLucasSplitting n)) ∧
    ∀ n : ℕ,
      (canonicalLucasSplitting (2 * n + 4)).map Prod.fst =
          (List.flatMap (fun x : ℕ => if x = 3 then [5] else if x = 4 then [4, 3, 4]
            else [5, 4, 5]))^[n] [4] ∧
        (canonicalLucasSplitting (2 * n + 5)).map Prod.fst =
          (List.flatMap (fun x : ℕ => if x = 3 then [5] else if x = 4 then [4, 3, 4]
            else [5, 4, 5]))^[n] [5] := by
  exact ⟨fun n hn ↦ canonicalLucasSplitting_tiling hn, fun n ↦
    ⟨(canonicalLucasSplitting_code n).2.1, (canonicalLucasSplitting_code n).2.2⟩⟩

private abbrev xiSubstitution : List Char → List Char :=
  List.flatMap (fun c => if c = 'a' then ['a', 'a', 'b'] else ['a', 'b'])

private abbrev xiDecoration : List Char → List ℕ :=
  List.flatMap (fun c => if c = 'a' then [5, 4] else [3, 4])

private theorem xiDecoration_semiconj : Function.Semiconj xiDecoration xiSubstitution κ := by
  intro w
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases hc : c = 'a'
    · simp only [xiDecoration, xiSubstitution, kappa, List.flatMap_cons, List.flatMap_append,
        ite_eq_left hc] at ih ⊢
      rw [ih]
      rfl
    · simp only [xiDecoration, xiSubstitution, kappa, List.flatMap_cons, List.flatMap_append,
        ite_eq_right hc] at ih ⊢
      rw [ih]
      rfl

/-- **Canonical splitting and coding of unions of two Lucas intervals.** Let $L_m$ denote the
$m$-th Lucas number and $\Lambda_m$ the Lucas interval, so $\Lambda_{2k} = [L_{2k}, L_{2k+1}]$
and $\Lambda_{2k+1} = [L_{2k+1} + 1, L_{2k+2} - 1]$. For $n \ge 2$, let $P_n$ be the canonical
splitting of $\Lambda_{2n-1}$ followed by the canonical splitting of $\Lambda_{2n}$, a list of
translations $\Lambda_k + t$. Then every index $k$ occurring in $P_n$ is $3$, $4$ or $5$, and
the intervals of $P_n$, taken in order, are adjacent with union $[L_{2n-1} + 1, L_{2n+1}]$.
Moreover, for every $n \ge 0$ the list of indices $k$ of $P_{n+2}$ (the coding $C(\Xi_{n+2})$,
where $\Xi_n = \Lambda_{2n-1} \cup \Lambda_{2n}$) equals $\delta(h^n(b))$, where $h$ is the
morphism $a \mapsto aab$, $b \mapsto ab$ on words over $\{a, b\}$ and $\delta$ is the morphism
$a \mapsto 54$, $b \mapsto 34$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 5 (`integers-2024-A24-thm-5`). -/
public theorem xi_canonical_splitting_coding :
    (∀ n : ℕ, 2 ≤ n →
      (∀ p ∈ canonicalLucasSplitting (2 * n - 1) ++ canonicalLucasSplitting (2 * n),
          p.1 = 3 ∨ p.1 = 4 ∨ p.1 = 5) ∧
        IsLucasTiling (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n + 1))
          (canonicalLucasSplitting (2 * n - 1) ++ canonicalLucasSplitting (2 * n))) ∧
    ∀ n : ℕ,
      (canonicalLucasSplitting (2 * n + 3) ++ canonicalLucasSplitting (2 * n + 4)).map Prod.fst =
        ((List.flatMap (fun c : Char => if c = 'a' then ['a', 'a', 'b'] else ['a', 'b']))^[n]
          ['b']).flatMap (fun c : Char => if c = 'a' then [5, 4] else [3, 4])
    := by
  constructor
  · intro n hn
    obtain ⟨hodd, htodd⟩ := lucasInterval_canonical_splitting_coding.1 (2 * n - 1) (by omega)
    obtain ⟨heven, hteven⟩ := lucasInterval_canonical_splitting_coding.1 (2 * n) (by omega)
    refine ⟨fun p hp => (List.mem_append.mp hp).elim (hodd p) (heven p), ?_⟩
    have ho : ¬Even (2 * n - 1) := by rw [Nat.even_iff]; omega
    have he : Even (2 * n) := even_two_mul _
    have hs : 2 * n - 1 + 1 = 2 * n := by omega
    have hpos : 0 < lucasNumber (2 * n) := by
      rw [← hs, lucasNumber_add_one_eq_fib_add_fib]
      exact Nat.add_pos_right _ (Nat.fib_pos.mpr (by omega))
    simp only [lucasIntervalLo, lucasIntervalHi, ite_eq_right ho, ite_eq_left he, hs]
      at htodd hteven
    exact htodd.append (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ lucasNumber (2 * n))]
      using hteven)
  · intro n
    have happ : Function.Semiconj₂ κ List.append List.append := fun _ _ => List.flatMap_append
    have hiter (u v : List ℕ) : κ^[n] (u ++ v) = κ^[n] u ++ κ^[n] v := happ.iterate n u v
    rw [List.map_append]
    change code (2 * n + 3) ++ code (2 * n + 4) = xiDecoration (xiSubstitution^[n] ['b'])
    rw [(canonicalLucasSplitting_code n).1, (canonicalLucasSplitting_code n).2.1, ← hiter]
    exact (xiDecoration_semiconj.iterate_right n ['b']).symm

end

end MetaMathlibExt
