# Kawamata's covering lemmas

Let $k$ be an algebraically closed field.

1. **Lemma 3.19.** Let $X$ be a projective nonsingular variety over $k$, $D = \sum_{j=1}^r D_j$ a
   reduced normal crossing divisor on $X$, and $N_1, \dots, N_r$ positive integers, none of them
   divisible by the characteristic of $k$. Then one can find a projective nonsingular variety $Z$
   with a finite morphism $\tau \colon Z \to X$ for which:
   - each $\tau^* D_j$ equals $N_j \cdot (\tau^* D_j)_{\mathrm{red}}$;
   - $\tau^* D$ has only normal crossings;
   - $\deg \tau$ divides $(\prod_{j=1}^r N_j)^m$ for some integer $m \ge 0$.
2. **Lemma 3.17.** Let $X$ be a projective nonsingular variety over $k$, $\mathcal{L}$ an invertible
   sheaf, $N \ge 1$ an integer prime to the characteristic of $k$, $D = \sum_j \alpha_j D_j$ an
   effective normal crossing divisor with $\mathcal{L}^N = \mathcal{O}_X(D)$, and $\pi \colon Y \to
   X$ the [cyclic cover defined by the N-th root](normalized-cyclic-covers.md) of a section of
   $\mathcal{L}^N$ with zero divisor $D$. Then one can find a nonsingular variety $T$ with a finite
   morphism $\delta \colon T \to Y$ for which:
   - $\deg \delta$ divides $N^m$ for some integer $m \ge 0$;
   - given reduced divisors $A$ and $B$ on $X$ that share no component with $D$ and such that $D +
     A + B$ has normal crossings, $T$ can be taken so that the pull-back of $D + A + B$ to $T$ has
     normal crossings while the pull-backs of $A$ and of $B$ to $T$ stay reduced.

Esnault and Viehweg state Lemma 3.19 for a quasi-projective $X$, and add a statement on liftings to
the Witt vectors $W_2(k)$; the case used here is the projective one, without liftings.

## Depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the cover $\pi \colon Y \to X$
- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for
  normal crossing divisors

## Proof depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the cyclic covers defined by roots
  of $H_i + D_1$ and of $\tau^* D$, and the identification $\pi_* \mathcal{O}_Y =
  \bigoplus_i \mathcal{L}^{(i)\,-1}$
- [Ramification of cyclic covers](ramification-of-cyclic-covers.md), for the étaleness of a cyclic
  cover off its branch divisor and its nonsingularity over the nonsingular part of that divisor
- [Rounding down Q-divisors and the sheaves L⁽ⁱ⁾](integral-parts-and-the-sheaves-l-i.md), for the
  sheaves $\mathcal{L}^{(i)}$ of a divisor divisible by $N$

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Lemma 3.17, p. 30, with its proof, p. 33; Lemma 3.19
  with its proof, pp. 31–32.
