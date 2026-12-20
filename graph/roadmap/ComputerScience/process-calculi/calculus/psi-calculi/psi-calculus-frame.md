# Psi-calculus frames and their entailment

Fix valid psi-calculus parameters. A frame is an assertion $\Psi\in\mathbf A$ under an ordered finite sequence $\vec b=(b_1,\ldots,b_k)$ of name binders, written $(\nu\vec b)\Psi$ for $k\ge 0$. This notation means successive atom abstractions from outermost $b_1$ to innermost $b_k$; representatives are identified up to alpha-equivalence. For the empty sequence the frame is written simply $\Psi$. Prefixing a frame with $(\nu c)$ adds $c$ as its outermost binder.

To compose two frames, take representatives $(\nu\vec b_1)\Psi_1$ and $(\nu\vec b_2)\Psi_2$ whose binder lists share no names and whose binders are fresh for the other representative's assertion. Their product is the frame $(\nu\vec b_1\vec b_2)(\Psi_1\otimes\Psi_2)$, with the lists concatenated in that order.

For $\varphi\in\mathbf C$, the frame $F$ entails $\varphi$ if $F$ has a representative $(\nu\vec b)\Psi$ such that every name in $\vec b$ is fresh for $\varphi$ and $\Psi\vdash\varphi$. Frames $F$ and $G$ are equivalent, written $F\simeq G$, if for every $\varphi\in\mathbf C$, $F$ entails $\varphi$ exactly when $G$ does.

## Depends on

- [Valid psi-calculus parameters](valid-psi-calculus-parameters.md)
- [Atom abstraction of a nominal set](../../../programming-language-semantics/nominal-sets/abs.md)
- [Setoid of α-equivalence](../../../programming-language-semantics/nominal-sets/abs-setoid.md)
- [Freshness of an atom for an element](../../../programming-language-semantics/nominal-sets/fresh.md)

## Proof depends on

None.

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", Logical Methods in Computer Science 7(1:11) (2011), doi:10.2168/LMCS-7(1:11)2011, §2.3, Definitions 2.4–2.5 and the frame-composition convention between them, p. 6.
