# The partial-counit criterion for the comparison inverse

Let $C,D$ be closed symmetric monoidal categories and $L\dashv F\dashv R$
with $F:D\to C$ strong symmetric monoidal and preserving internal Homs. Use
$d\in C$, $b:R1_C\cong Ld$, and the canonical induction projection
isomorphism $L(FY\otimes X)\cong Y\otimes LX$. Write $L^\# X=L(X\otimes d)$.
Let $\tau_Y:Y\to L^\# FY$ be obtained from $1_D\to R1_C\xrightarrow{b}Ld$ by
tensoring with $Y$ and using the inverse projection isomorphism. Let
$\omega_X=L^\#(\varepsilon_X)\circ\tau_{RX}$, where $\varepsilon$ is the
counit of $F\dashv R$. For $Y\in D$, put

$$
\xi^{\rm form}_Y:FL^\# FY\cong FY\otimes FLd
\xrightarrow{1\otimes(\varepsilon_{1_C}\circ F(b^{-1}))}FY\otimes 1_C\cong FY.
$$

Fix $X\in C$ and $\xi:FL^\#X\to X$. If

$$
\xi\circ FL^\#(\varepsilon_X)=\varepsilon_X\circ\xi^{\rm form}_{RX},
\qquad L^\#(\xi)\circ\tau_{L^\# X}=1_{L^\# X},
$$

then $\omega_X$ is invertible, with inverse the $F\dashv R$ adjunct
$\psi_X:L^\# X\to RX$ of $\xi$.

## Proof sketch

The triangle identity for $F\dashv R$ gives
$\xi^{\rm form}_Y\circ F(\tau_Y)=1_{FY}$. The partial-naturality equality
therefore implies $\xi\circ F(\omega_X)=\varepsilon_X$. Taking adjuncts
gives $\psi_X\circ\omega_X=1_{RX}$. By naturality of $\tau$ and
$\varepsilon_X\circ F(\psi_X)=\xi$, the other composite is
$\omega_X\circ\psi_X=L^\#(\xi)\circ\tau_{L^\#X}=1_{L^\#X}$.

## Depends on

- [The closed-monoidal Wirthmüller comparison data](wirthmuller-context-data.md)
- [The canonical shifted-adjunction comparison map](wirthmuller-adjunction-comparison-map.md)

## Proof depends on

- [adjunction](../../../adjunctions-and-kan-extensions/adjunction.md)

## Sources

- H. Fausk, P. Hu and J. P. May, *Isomorphisms between left and right adjoints*,
  Theory and Applications of Categories 11 (2003), 107–131, [published edition](https://tac.mta.ca/tac/volumes/11/4/11-04.pdf),
  Proposition 6.3 and its proof, (6.8)–(6.14), pp. 122–123.
