# The positive norm functional of an abstract L-space

Let $E$ be a real Banach lattice: a real Banach space with a lattice order compatible with translations and multiplication by nonnegative scalars, and with solid norm. Assume that $\|u+v\|=\|u\|+\|v\|$ for every $u,v\ge0$ (the abstract $L$-space axiom). There is a unique bounded real-linear functional $\varphi:E\to\mathbb R$ satisfying $\varphi(u)=\|u\|$ for $u\ge0$. It is positive, satisfies $\|\varphi\|\le1$, and is given by

$$\varphi(x)=\|x^+\| - \|x^-\|,\qquad \varphi(|x|)=\|x\|,$$

where $x^+=x\vee0$, $x^-=(-x)\vee0$, and $|x|=x^++x^-$. The formulation includes the zero space. The hypothesis is additivity on the **whole** positive cone, not just on disjoint positives.

## Proof sketch

Every vector decomposes as $u-v$ with $u,v\ge0$: translating the supremum gives $x^+-x=x^-$. The identity $x^++x^-=|x|$ follows from $2(x\vee0)-x=x\vee(-x)$ by positive homogeneity and translation of the supremum. Assign $\varphi(u-v)=\|u\|-\|v\|$. If $u-v=u'-v'$, then $u+v'=u'+v$ and positive-cone additivity makes the assignment independent of the decomposition. Adding decompositions and scaling by nonnegative real numbers proves the corresponding linearity laws; negation exchanges the two positive terms. Positivity and uniqueness follow from the defining values on the generating cone. Since $-|x|\le x\le |x|$, positivity and solidity give $|\varphi(x)|\le\varphi(|x|)=\||x|\|=\|x\|$.

## Depends on

- [Normed vector space](normed-space.md)
- [Solid norms on lattice-ordered additive groups](solid-norm.md)

## Sources

- D. H. Fremlin, [*Measure Theory*, Vol. 3, *Measure Algebras*, Chapter 35](https://www1.essex.ac.uk/maths/people/fremlin/chap35.pdf), §354M, printed p. 32 (positive-cone additivity), and Proposition 356P(b), printed p. 53 (the functional and its formula, with the positive-cone extension from 355D). Online sections dated 18 August 2008 (§354) and 5 October 2004 (§356).
