# Derivatives, diagonalization, dilation and interlacing of stable polynomials

Let $n \ge 2$, and let $f, g_1, g_2 \in \mathbb{R}[w_1, \dots, w_n]$ be stable polynomials with
$f \prec g_1$ and $f \prec g_2$, where $\prec$ is the interlacing relation. Then:

1. the partial derivative $\partial_1 f$ is stable and $\partial_1 f \prec f$;
2. the diagonalization $f(w_1, w_1, w_3, \dots, w_n)$ is stable;
3. the dilation $f(a_1 w_1, \dots, a_n w_n)$ is stable for every $a \in \mathbb{R}^n$ with
   nonnegative entries;
4. if $f$ is not the zero polynomial, then $f \prec \theta_1 g_1 + \theta_2 g_2$ for all real
   $\theta_1, \theta_2 \ge 0$.

## Depends on

- [Stable polynomials](is-stable.md)
- [Interlacing of stable polynomials](interlacing-of-stable-polynomials.md)

## Remarks

The source's claims beyond the statement above. Its Lemma 2.9 (p. 11) has a fifth item: for
stable polynomials $h_1, h_2$ with $h_1 \prec f$ and $h_2 \prec f$, if $f$ is not the zero
polynomial, then $\theta_1 h_1 + \theta_2 h_2 \prec f$ for all real $\theta_1, \theta_2 \ge 0$.
The text after the lemma (p. 11) deduces from item 1 that $f + \theta w_i \partial_j f$ is stable
for every stable $f$, all indices $i, j$ and every real $\theta \ge 0$.

## Sources

- As cited in P. Brändén and J. Huh, *Lorentzian polynomials*, arXiv:1902.03719v8, Lemma 2.9
  (p. 11), https://arxiv.org/abs/1902.03719 (published in Ann. of Math. 192 (2020), 821–891;
  locators follow arXiv:1902.03719v8 and were not confirmed against the published text);
  referred there to J. Borcea, P. Brändén and T. Liggett, *Negative dependence and the geometry
  of polynomials*, J. Amer. Math. Soc. 22 (2009), 521–567, Section 4 (item 1), and to D. Wagner,
  Bull. Amer. Math. Soc. (N.S.) 48 (2011), Section 2, and J. Borcea and P. Brändén, Proc. Lond.
  Math. Soc. 101 (2010), Section 2 (the rest).
