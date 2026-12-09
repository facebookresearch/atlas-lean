# Zipper (single-stretch) approximation of the helix–coil transition

Restricting the Zimm–Bragg ensemble to configurations with at most one helical stretch yields the zipper partition function $q_{\mathrm{zip}}(n) = 1 + \sigma \sum_{k=1}^n (n - k + 1) s^k$, with explicit closed forms for both $s \neq 1$ and $s = 1$.

**Setting.** Work in the [Zimm–Bragg model of the helix–coil transition](zimm-bragg-helix-coil-model.md) with chain length $n \ge 1$ and parameters $s, \sigma > 0$, restricted to the **single-stretch (zipper) ensemble** $\{w \in \{C, H\}^n : \nu_H(w) \le 1\}$, with partition function $q_{\mathrm{zip}}(n) = \sum_{\nu_H \le 1} s^{n_H}\sigma^{\nu_H}$ and fractional helicity $\theta_H = \frac{1}{n}\langle n_H \rangle_{\mathrm{zip}}$.

**Lemma.**

1. *Combinatorial sum and closed form ($s \neq 1$).* For every $n \ge 1$ and $s, \sigma > 0$, there are exactly $n - k + 1$ configurations having a single helical stretch of length $k \in \{1, \dots, n\}$, so

    $$
    q_{\mathrm{zip}}(n) = 1 + \sigma \sum_{k=1}^n (n - k + 1)\,s^k,
    $$

    the probability of having $k \ge 1$ helical segments is $P_k = (n - k + 1)\sigma s^k / q_{\mathrm{zip}}(n)$, and the all-coil probability is $P_0 = 1 / q_{\mathrm{zip}}(n)$. For $s \neq 1$,

    $$
    q_{\mathrm{zip}}(n) = 1 + \frac{\sigma s^2}{(s - 1)^2}\left(s^n + \frac{n}{s} - (n + 1)\right),
    $$

    and the fractional helicity is

    $$
    \theta_H = \frac{s}{n}\,\frac{\partial \ln q_{\mathrm{zip}}}{\partial s} = \frac{\sigma s\big(n s^{n+2} - (n + 2) s^{n+1} + (n + 2) s - n\big)}{n(s - 1)\big((s - 1)^2 + \sigma s(s^{n+1} + n - (n + 1) s)\big)}.
    $$

2. *Values at $s = 1$.* At $s = 1$,

    $$
    q_{\mathrm{zip}}(n)\big|_{s=1} = 1 + \frac{\sigma n(n + 1)}{2}, \qquad \theta_H\big|_{s=1} = \frac{\sigma(n + 1)(n + 2)}{6\,q_{\mathrm{zip}}(n)|_{s=1}}.
    $$

## Depends on

- [Zimm–Bragg model of the helix–coil transition](zimm-bragg-helix-coil-model.md)

## Proof depends on

- [Zimm–Bragg model of the helix–coil transition](zimm-bragg-helix-coil-model.md)
- [Mean occupancy as a logarithmic derivative of the binding polynomial](../cooperativity-and-allostery/mean-occupancy-as-logarithmic-derivative.md)

## Sources

- J. Schreck and J.-M. Yuan, "Statistical Mechanical Treatments of Protein Amyloid Formation", *International Journal of Molecular Sciences* 14(9) (2013), 17420–17452, <https://doi.org/10.3390/ijms140917420> (PMC3794734): section "3.1. Partition Function for Helix-Coil Transitions in Proteins", Eq. (1) (single-stretch zipper partition function sum and placement degeneracy $n - k + 1$), and section "3.2. Thermodynamic Properties of Proteins", Eq. (6) (helicity logarithmic derivative).
- A. Badasyan, "System Size Dependence in the Zimm–Bragg Model: Partition Function Limits, Transition Temperature and Interval", *Polymers* 13(12) (2021), 1985, <https://doi.org/10.3390/polym13121985> (PMC8235631): section "3.1.3. Short Chain Limit or Single Sequence Approximation", Eq. (23) (single-sequence zipper closed form at $N = n + 1$).
- A. Tokmakoff, *Concepts in Biophysical Chemistry* (graduate lecture notes, page modified 2025-02-11), Section 18.1 "Helix–Coil Transition" (<https://chem.libretexts.org/Bookshelves/Biological_Chemistry/Concepts_in_Biophysical_Chemistry_%28Tokmakoff%29/05:_Cooperativity/18:_Cooperativity/18.01:_HelixCoil_Transition>): subsection "Zipper model" (placement count $n - k + 1$, closed form, class probabilities $P_k, P_0$, and helicity formula).
