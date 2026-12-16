# E₁-degeneration for the eigensheaves of cyclic covers

Let $X$ be a projective nonsingular variety over an algebraically closed field $k$ of characteristic
zero, $D = \sum_{j=1}^r \alpha_j D_j$ an effective normal crossing divisor, $\mathcal{L}$ an invertible
sheaf and $N \ge 1$ an integer with $\mathcal{L}^N = \mathcal{O}_X(D)$. For $0 \le i \le N - 1$ let
$\nabla^{(i)} \colon \mathcal{L}^{(i)\,-1} \to \Omega^1_X(\log D^{(i)}) \otimes \mathcal{L}^{(i)\,-1}$
be the integrable logarithmic connection with poles along $D^{(i)} = \sum_{j \,:\, i\alpha_j/N \notin
\mathbb{Z}} D_j$ from [logarithmic connections on cyclic covers](logarithmic-connections-on-cyclic-covers.md).
Then:

1. (Theorem 3.2 b)) The Hodge to de Rham spectral sequence of the logarithmic de Rham complex
   $(\Omega^\bullet_X(\log D^{(i)}) \otimes \mathcal{L}^{(i)\,-1}, \nabla^{(i)}_\bullet)$,

    $$E_1^{ab} = H^b(X, \Omega^a_X(\log D^{(i)}) \otimes \mathcal{L}^{(i)\,-1}) \Longrightarrow
    \mathbb{H}^{a+b}(X, \Omega^\bullet_X(\log D^{(i)}) \otimes \mathcal{L}^{(i)\,-1}),$$

    degenerates at $E_1$.
2. (Theorem 3.2 c)) Let $A$ and $B$ be reduced divisors such that no two of $A$, $B$ and $D^{(i)}$
   share a component and $A + B + D^{(i)}$ has normal crossings. Then $\nabla^{(i)}$ gives rise to a
   logarithmic connection

    $$\mathcal{O}_X(-B) \otimes \mathcal{L}^{(i)\,-1} \to \Omega^1_X(\log (A + B + D^{(i)}))(-B)
    \otimes \mathcal{L}^{(i)\,-1},$$

    whose Hodge to de Rham spectral sequence

    $$E_1^{ab} = H^b(X, \Omega^a_X(\log (A + B + D^{(i)}))(-B) \otimes \mathcal{L}^{(i)\,-1})
    \Longrightarrow \mathbb{H}^{a+b}(X, \Omega^\bullet_X(\log (A + B + D^{(i)}))(-B) \otimes
    \mathcal{L}^{(i)\,-1})$$

    also degenerates at $E_1$.

## Depends on

- [Logarithmic connections on cyclic covers](logarithmic-connections-on-cyclic-covers.md), for the
  connections $\nabla^{(i)}$
- [Rounding down Q-divisors and the sheaves L⁽ⁱ⁾](integral-parts-and-the-sheaves-l-i.md), for the
  sheaves $\mathcal{L}^{(i)}$ and the divisors $D^{(i)}$

## Proof depends on

- [Kawamata's covering lemmas](kawamata-covering-lemmas.md), for a projective nonsingular $T$ finite
  and flat over $X$ through the cyclic cover, on which $D$, $A$ and $B$ pull back to normal crossing
  divisors and $A$ and $B$ to reduced ones
- [Logarithmic connections on cyclic covers](logarithmic-connections-on-cyclic-covers.md), for the
  splitting of the direct image of the logarithmic de Rham complex of the cover into the complexes of
  the $\nabla^{(i)}$
- [Logarithmic Hodge to de Rham degeneration in characteristic zero](logarithmic-hodge-to-de-rham-degeneration.md),
  for the degeneration on $T$, of its Hodge to de Rham spectral sequence in item 1 and of its
  logarithmic version along the pull-backs of $A$ and $B$ in item 2

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Theorem 3.2 b) and c), p. 20; the proof of Theorem 3.2
  in characteristic zero from Lemma 3.17, pp. 30–31, with Remark 3.18 a); Corollary 10.23 and the
  paragraph after it, p. 124.
