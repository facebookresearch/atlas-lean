# Correspondence limit of Bohr transition frequencies

For the Bohr levels $-R/n^2$, the frequency of the transition $n \to n - k$ divided by $k$ times the orbital frequency of the $n$th orbit is $n(2n - k)/\big(2(n - k)^2\big)$, which exceeds $1$ and tends to $1$ as $n \to \infty$; the factor one half in Bohr's rule is the only one with this limit.

Let $R > 0$ and $h > 0$. For integers $n \ge 1$ let $E_n = -R/n^2$ and $f_n = 2R / (h n^3)$, the levels and orbital frequencies of [Bohr's circular orbits](bohr-circular-orbits-of-a-one-electron-atom.md). For $1 \le k < n$ let $\nu_{n, k} = (E_n - E_{n-k}) / h$ be the frequency emitted in the transition from $n$ to $n - k$.

1. $\nu_{n, k} = \dfrac{R}{h} \cdot \dfrac{k(2n - k)}{n^2 (n - k)^2}$.
2. $\dfrac{\nu_{n, k}}{k f_n} = \dfrac{n(2n - k)}{2(n - k)^2} > 1$, and for fixed $k$ this ratio tends to $1$ as $n \to \infty$, with $\dfrac{\nu_{n, k}}{k f_n} - 1 = \dfrac{3k}{2n} + O(n^{-2})$.
3. For $n \ge 2$, $f_n < \nu_{n, 1} < f_{n-1}$: the frequency emitted lies strictly between the orbital frequencies before and after the transition.
4. Let $c > 0$ and replace Bohr's rule by $W_n = c\, n h f_n$ for circular Coulomb orbits, all else as in the orbit page. Then $E_n = -R_c / n^2$ with $R_c = R / (4c^2)$, and $\nu_{n, 1} / f_n \to 2c$ as $n \to \infty$. So the transition frequencies approach the orbital frequency for large $n$ exactly when $c = \tfrac12$.

Part 4 is Bohr's argument: classical electrodynamics predicts radiation at the orbital frequency and its multiples, which slow transitions between neighbouring large orbits should reproduce. The model assumes the frequency emitted is the energy difference divided by $h$.

## Expansion

Part 1: $1/(n - k)^2 - 1/n^2 = k(2n - k)/(n^2(n - k)^2)$. Part 2: divide by $k f_n$; the ratio exceeds $1$ because $n(2n - k) - 2(n - k)^2 = k(3n - 2k) > 0$ for $k < n$. Part 3: $\nu_{n,1} < f_{n-1}$ reduces to $(2n - 1)(n - 1) < 2n^2$, and $\nu_{n,1} > f_n$ to part 2 with $k = 1$. Part 4: $T/f = \pi L$ gives $L_n = 2cn\hbar$; a circular orbit with angular momentum $L$ has $W = m k^2/(2L^2)$ and $f = m k^2/(2\pi L^3)$, so $E_n = -R/(4c^2 n^2)$ and $n^3 f_n = m k^2/(16\pi c^3 \hbar^3)$, while $n^3 \nu_{n,1} \to 2R_c/h = m k^2/(8\pi c^2 \hbar^3)$; the ratio is $2c$.

Statement prerequisites:

- [Bohr's circular orbits of a one-electron atom](bohr-circular-orbits-of-a-one-electron-atom.md): the levels $E_n$, the frequencies $f_n$ and the rule $W = \tfrac12 n h f$

Proof prerequisites:

- [Bohr's circular orbits of a one-electron atom](bohr-circular-orbits-of-a-one-electron-atom.md): $f_n = 2R/(h n^3)$ and the relation $T/f = \pi L$ used in part 4

## Sources

- N. Bohr, "On the constitution of atoms and molecules", *Philosophical Magazine*, Series 6, 26 (1913), 1–25, Part I, Section 3, pp. 12–14: the transitions $\tau = N \to N - 1$ and $N \to N - n$ for large $N$, and the choice $f(\tau) = \tau/2$. [doi:10.1080/14786441308634955](https://doi.org/10.1080/14786441308634955)
- Physlib, `QuantumMechanics.HydrogenAtom.transitionFrequency_eq`, the Rydberg formula for the transition frequencies between the same levels. [Physlib/QuantumMechanics/Hydrogen/Rydberg.lean](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Hydrogen/Rydberg.lean#L274)
