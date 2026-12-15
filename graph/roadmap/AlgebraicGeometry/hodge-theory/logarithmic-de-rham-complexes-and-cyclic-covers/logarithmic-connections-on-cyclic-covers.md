# Logarithmic connections on cyclic covers

Let $X$ be a nonsingular variety over an algebraically closed field $k$, $\mathcal{L}$ an invertible
sheaf, $N \ge 1$ an integer prime to the characteristic of $k$, $D = \sum_{j=1}^r \alpha_j D_j$ an
effective divisor with $\mathcal{L}^N = \mathcal{O}_X(D)$, $s \in H^0(X, \mathcal{L}^N)$ a section
with zero divisor $D$, and $\pi \colon Y \to X$ the
[cyclic cover obtained by taking the N-th root of s](normalized-cyclic-covers.md), so that $\pi_*
\mathcal{O}_Y = \bigoplus_{i=0}^{N-1} \mathcal{L}^{(i)\,-1}$, with the divisors $D^{(i)} = \sum_{j
\,:\, i\alpha_j/N \notin \mathbb{Z}} D_j$ of [integral parts](integral-parts-and-the-sheaves-l-i.md).

1. **Lemma.** Assume that $D_{\mathrm{red}}$ is nonsingular. Then:
   - (Hurwitz's formula) $\pi^* \Omega^b_X(\log D) = \Omega^b_Y(\log \pi^* D)$ for every $b$;
   - the differential $d$ of $Y$ induces an integrable logarithmic connection

        $$\pi_*(d) \colon \bigoplus_{i=0}^{N-1} \mathcal{L}^{(i)\,-1} \to \pi_* \Omega^1_Y(\log
        \pi^* D) = \bigoplus_{i=0}^{N-1} \Omega^1_X(\log D) \otimes \mathcal{L}^{(i)\,-1},$$

        compatible with the direct sums;
   - its component $\nabla^{(i)} \colon \mathcal{L}^{(i)\,-1} \to \Omega^1_X(\log D) \otimes
     \mathcal{L}^{(i)\,-1}$ is an integrable logarithmic connection with residue
     $\operatorname{Res}_{D_j}(\nabla^{(i)}) = \bigl(\frac{i\alpha_j}{N} - [\frac{i\alpha_j}{N}]\bigr)
     \cdot \mathrm{id}$ along $D_j$;
   - $\pi_* \Omega^b_Y = \bigoplus_{i=0}^{N-1} \Omega^b_X(\log D^{(i)}) \otimes
     \mathcal{L}^{(i)\,-1}$ for every $b$;
   - the differential $\pi_*(d) \colon \pi_* \mathcal{O}_Y \to \pi_* \Omega^1_Y$ is the direct sum
     of the $\nabla^{(i)} \colon \mathcal{L}^{(i)\,-1} \to \Omega^1_X(\log D^{(i)}) \otimes
     \mathcal{L}^{(i)\,-1}$.
2. **Theorem 3.2 a).** Let $X$ be projective and $D$ a normal crossing divisor. Then for $i = 0,
   \dots, N - 1$ the sheaf $\mathcal{L}^{(i)\,-1}$ has an integrable logarithmic connection

    $$\nabla^{(i)} \colon \mathcal{L}^{(i)\,-1} \to \Omega^1_X(\log D^{(i)}) \otimes
    \mathcal{L}^{(i)\,-1}$$

    with poles along $D^{(i)}$, whose residue along $D_j$ is multiplication by $(i\alpha_j - N
    [\frac{i\alpha_j}{N}]) \cdot N^{-1} \in k$.

## Depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the cover $\pi \colon Y \to X$ and
  the decomposition of $\pi_* \mathcal{O}_Y$
- [Integrable logarithmic connections and their residues](integrable-logarithmic-connections.md),
  for logarithmic connections and residues
- [Integral parts of Q-divisors and the sheaves L⁽ⁱ⁾](integral-parts-and-the-sheaves-l-i.md), for
  the sheaves $\mathcal{L}^{(i)}$ and the divisors $D^{(i)}$

## Proof depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for the local structure of the cover,
  in particular the equation $g^N = u^a f_1$ of $(\pi^* D_1)_{\mathrm{red}}$, and the action of the
  cyclic group
- [Logarithmic differential forms along a normal crossing divisor](logarithmic-differential-forms.md),
  for the local frames of $\Omega^b_X(\log D)$

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Lemma 3.16 with its proof, pp. 28–29; Theorem 3.2 a),
  p. 20, and its proof, p. 30.
