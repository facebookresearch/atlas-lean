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

## Proof sketch

The unitization product and the original module laws give

$$
 \begin{aligned}
 (x\cdot(\lambda,b))\cdot(\mu,c)
 &=\lambda\mu x+\mu(xb)+\lambda(xc)+x(bc)\\
 &=x\cdot\bigl((\lambda,b)(\mu,c)\bigr).
 \end{aligned}
$$

The element $(1,0)$ acts as the identity. Additivity and complex linearity
of the pairing are inherited. Its right $B^+$-linearity follows from

$$
 \begin{aligned}
 \langle x,y\cdot(\lambda,b)\rangle_{B^+}
 &=\lambda\iota_B(\langle x,y\rangle_B)
   +\iota_B(\langle x,y\rangle_B)\iota_B(b)\\
 &=\langle x,y\rangle_{B^+}(\lambda,b).
 \end{aligned}
$$

The coefficient inclusion preserves the involution and positive elements:
if $h\in B$ is positive, then
$\iota_B(h)=\iota_B(h^{1/2})^*\iota_B(h^{1/2})$ is positive in $B^+$.
Injectivity preserves positive definiteness. The inclusion is isometric,
so

$$
 \|\langle x,x\rangle_{B^+}\|
 =\|\langle x,x\rangle_B\|=\|x\|^2.
$$

Thus the given norm, topology and completeness are unchanged. Right module
factorization writes every $x\in E$ as $x=yb$ with $y\in E$ and $b\in B$;
hence the original closed $B$-span remains $\overline{EB}=E$.

## Depends on

- [C-star modules with a specified norm](../gns-construction/hilbert-cstar-modules-and-weights/norm-compatible-right-cstar-modules.md)
- [Coefficient inclusion into a unitization](unitization-coefficient-inclusion.md)

## Proof depends on

- [The unitization preserves the coefficient norm](unitization-coefficient-norm.md)
- [Exists right factor](../../not-yet-classified/factorization/exists-right-factor.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Theorem 13.6.2, opening unitization reduction and EB=E passage, printed p.112; §13.1 Hilbert-module axioms.

- Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press, 1998, Theorem 13.6.2 and the opening unitization reduction in its proof.

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Theorem 13.6.2, opening unitization reduction and EB=E passage, printed p.112; §13.1 Hilbert-module axioms.
