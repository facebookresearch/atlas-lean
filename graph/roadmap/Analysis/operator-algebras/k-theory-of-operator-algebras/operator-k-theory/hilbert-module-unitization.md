# A Hilbert module over the unitized coefficient algebra

Let $B$ be a possibly nonunital complex C-star algebra and $E$ a complete
right Hilbert $B$-module. The coefficient inner product is conjugate-linear
in the first variable and linear in the second; $E$ has its given norm
$\|x\|^2=\|\langle x,x\rangle_B\|$.

Write $B^+=\mathbb C\oplus B$ for its unitization and
$\iota_B(b)=(0,b)$. Regard the same carrier $E$ as a unital right
$B^+$-module by

$$
 x\cdot(\lambda,b)=\lambda x+xb.
$$

Give it the $B^+$-valued pairing

$$
 \langle x,y\rangle_{B^+}=\iota_B(\langle x,y\rangle_B).
$$

These operations form a complete right Hilbert $B^+$-module with the same
norm and topology. In particular, $x\cdot(1,0)=x$, the original action
is recovered on $(0,b)$, and
$\|\langle x,x\rangle_{B^+}\|=\|\langle x,x\rangle_B\|=\|x\|^2$.
No sigma-unitality, fullness, nonzero module or nonzero algebra assumption
is imposed. The original closed $B$-span remains $\overline{EB}=E$.

## Depends on

- [Norm-compatible right C-star modules](../../representations-and-states/gns-construction/hilbert-cstar-modules-and-weights/norm-compatible-right-cstar-modules.md).
- [Coefficient inclusion into a unitization](unitization-coefficient-inclusion.md).

## Proof depends on

- [Preservation of the coefficient norm](unitization-coefficient-norm.md).
- [Right module factorization](../../hilbert-c-star-modules/support-and-fullness-of-hilbert-c-modules/weighted-norm-estimates-and-right-hilbert-module/exists-right-factor.md).

## Expansion

Use the displayed action and pairing on the original carrier. Verify the
right-module and pairing laws with the unitization product, star and scalar
operations, and prove positivity by applying the coefficient inclusion to
$\langle x,x\rangle_B$. Preserve the given norm through the separate
coefficient-norm lemma. This is the input for the unitization reduction in
stabilization; it does not assert the absorption unitary.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press, 1998, Theorem 13.6.2 and the opening unitization reduction in its proof.
