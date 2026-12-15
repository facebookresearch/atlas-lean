# Kawamata's covering lemmas

Let $k$ be an algebraically closed field.

1. **Lemma 3.19.** Let $X$ be a projective nonsingular variety over $k$, $D = \sum_{j=1}^r D_j$ a
   reduced normal crossing divisor on $X$, and $N_1, \dots, N_r$ positive integers prime to the
   characteristic of $k$. Then there are a projective nonsingular variety $Z$ and a finite morphism
   $\tau \colon Z \to X$ such that:
   - $\tau^* D_j = N_j \cdot (\tau^* D_j)_{\mathrm{red}}$ for $j = 1, \dots, r$;
   - $\tau^* D$ is a normal crossing divisor;
   - the degree of $\tau$ divides a power of $\prod_{j=1}^r N_j$.
2. **Lemma 3.17.** Let $X$ be a projective nonsingular variety over $k$, $\mathcal{L}$ an invertible
   sheaf, $N \ge 1$ an integer prime to the characteristic of $k$, $D = \sum_j \alpha_j D_j$ an
   effective normal crossing divisor with $\mathcal{L}^N = \mathcal{O}_X(D)$, and $\pi \colon Y \to
   X$ the [cyclic cover obtained by taking the N-th root](normalized-cyclic-covers.md) of a section
   of $\mathcal{L}^N$ with zero divisor $D$. Then there are a nonsingular variety $T$ and a finite
   morphism $\delta \colon T \to Y$ such that:
   - the degree of $\delta$ divides a power of $N$;
   - if $A$ and $B$ are reduced divisors on $X$ without common components with $D$ such that $D +
     A + B$ has normal crossings, then $T$ can be chosen so that $(\pi \circ \delta)^*(D + A + B)$
     is a normal crossing divisor and $(\pi \circ \delta)^* A$ and $(\pi \circ \delta)^* B$ are
     reduced.

Esnault and Viehweg state Lemma 3.19 for a quasi-projective $X$, and add a statement on liftings to
the Witt vectors $W_2(k)$; the case used here is the projective one, without liftings.

## Depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the cover $\pi \colon Y \to X$
- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for
  normal crossing divisors

## Proof depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the cyclic covers obtained by
  taking roots of $H_i + D_1$ and of $\tau^* D$, and the identification $\pi_* \mathcal{O}_Y =
  \bigoplus_i \mathcal{L}^{(i)\,-1}$
- [Ramification of cyclic covers](ramification-of-cyclic-covers.md), for the étaleness of a cyclic
  cover off its branch divisor and its nonsingularity over the nonsingular part of that divisor
- [Integral parts of Q-divisors and the sheaves L⁽ⁱ⁾](integral-parts-and-the-sheaves-l-i.md), for
  the sheaves $\mathcal{L}^{(i)}$ of a divisor divisible by $N$

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Lemma 3.17, p. 30, with its proof, p. 33; Lemma 3.19
  with its proof, pp. 31–32.
