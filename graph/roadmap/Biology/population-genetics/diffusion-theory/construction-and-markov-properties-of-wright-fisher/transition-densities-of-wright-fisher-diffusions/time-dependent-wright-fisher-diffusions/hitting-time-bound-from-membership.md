# A visit bounds the hitting time from above

Let $I$ be a conditionally complete linear order: every nonempty subset bounded below has an infimum, and every nonempty subset bounded above has a supremum. Let $\Omega$ and $E$ be sets, $X_i : \Omega \to E$ a map for each $i \in I$, and $B \subseteq E$.

For $s,T \in I$ and $\omega \in \Omega$, suppose $s \le T$ and $X_T(\omega) \in B$. Then the [hitting time from $s$](hitting-time-from-a-starting-time.md) satisfies

$$\tau_B^s(\omega) \le T.$$

Here $\tau_B^s$ uses the infimum of the visit times at or after $s$, with an extra greatest element for no visit. The bound requires neither continuity of the path nor absorption in $B$.

## Sources

- Mathlib, [`MeasureTheory.hittingAfter_le_of_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/HittingTime.lean#L217-L221), with the [time order and variables](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/HittingTime.lean#L107).
