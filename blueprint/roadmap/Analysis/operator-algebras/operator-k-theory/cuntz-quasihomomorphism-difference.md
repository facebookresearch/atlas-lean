# The split-exact difference of a Cuntz pair

Let $A$ and $J$ be separable complex C*-algebras. Let $J\triangleleft E$ be a specified closed ideal and let $(\varphi_+,\varphi_-)$ be a Cuntz pair from $A$ to $J$ through $E$. The ambient $E$ need not be separable. Let $F$ be a covariant functor from separable complex C*-algebras and $*$-homomorphisms to abelian groups. Assume $F$ is split exact: for a short exact sequence with a $*$-homomorphism section it sends the ideal inclusion to the kernel inclusion of the quotient map and takes the sequence to a split short exact sequence.

Define the C*-algebra and maps

$$
D_\varphi=\{(a,x)\in A\oplus E:q(x)=q(\varphi_+(a))\},\quad
j(b)=(0,b),\quad p(a,x)=a,\quad s_\pm(a)=(a,\varphi_\pm(a)),
$$

where $q:E\to E/J$. The difference is the unique homomorphism $\Delta_{F,J}(\varphi_+,\varphi_-):F(A)\to F(J)$ characterized by

$$
F(j)\Delta_{F,J}(\varphi_+,\varphi_-)=F(s_+)-F(s_-).
$$

It is zero for equal maps. Neither compact stability nor homotopy invariance is needed for this construction.

## Proof sketch

The defining equality makes $D_\varphi$ a closed $*$-subalgebra of $A\oplus E$. The map $(a,b)\mapsto(a,\varphi_+(a)+b)$ is a continuous surjection from the product of the separable normed spaces $A$ and $J$ to $D_\varphi$, so $F$ is defined on this pullback. The kernel of $p$ is exactly $j(J)$ and both $s_\pm$ are $*$-homomorphism sections of $p$. Since $F(p)F(s_\pm)$ is the identity, the difference factors uniquely through the injective $F(j)$. Equivalently one can apply any homomorphism left inverse of $F(j)$ to the difference, with the same value. If the maps are equal, injectivity gives zero.

For a $*$-homomorphism $g:E\to E'$ taking $J$ into a specified separable closed ideal $J'$, the map $(a,x)\mapsto(a,g(x))$ intertwines both sections and restricts on the ideal to $g|_J:J\to J'$. Applying $F$ and using injectivity on the new ideal proves that the difference for $(g\varphi_+,g\varphi_-)$ is $F(g|_J)\Delta_{F,J}(\varphi_+,\varphi_-)$. This argument works within the separable pullbacks even if the ambient algebras are not separable.

## Depends on

- [A Cuntz pair modulo a fixed ideal](cuntz-quasihomomorphism.md)
- [Closed ideals and quotient identifications in C*-extensions](../../not-yet-classified/basic/cstar-extension.md)

## Expansion

Construct the C*-pullback with the inherited product norm and prove its separability from the displayed coordinate parametrization. Use the actual two section maps to identify the factorization through the ideal inclusion after applying the split-exact functor.

## Sources

- Nigel Higson, [*A characterization of KK-theory*](https://msp.org/pjm/1987/126-2/pjm-v126-n2-p04-s.pdf), *Pacific Journal of Mathematics* 126 (1987), 253–276, Definitions 3.3 and 3.4, p. 266. The displayed argument uses his split-extension calculation before the inverse compact-corner map, with $J$ in place of the specific ideal $\mathcal K\otimes B$.
- Joachim Cuntz and James Gabe, [*Generalized homomorphisms and KK with extra structures*](https://www.uni-muenster.de/FB10/mjm/acc/mjm-Cuntz.pdf), Münster Journal of Mathematics accepted manuscript, §2, p. 201, for a prequasihomomorphism with a specified closed ideal and its coefficient map.
