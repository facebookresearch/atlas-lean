# Plurisubharmonic boundary estimate on a closed analytic disc

Let $U\subseteq\mathbb C^n$ be open, $n\ge1$, and let $u:U\to\mathbb R\cup\{-\infty\}$ be plurisubharmonic. Write $\mathbb D=\{\zeta\in\mathbb C:|\zeta|<1\}$. Suppose $\phi:\overline{\mathbb D}\to U$ is continuous and its restriction to $\mathbb D$ is holomorphic and nonconstant. Then $u\circ\phi$ is subharmonic on $\mathbb D$ and

$$
u(\phi(\zeta))\le\sup_{|\eta|=1} u(\phi(\eta))\qquad(\zeta\in\overline{\mathbb D}).
$$

The supremum is in the extended reals and may equal $-\infty$.

## Depends on

- [Closed analytic discs and the compactness condition for their images](closed-analytic-discs.md)
- [Plurisubharmonicity on an open set by restriction to complex lines](../../complex-hessian/line-tests-for-plurisubharmonicity/plurisubharmonic-on-an-open-set.md)
- [Extended-real subharmonic comparison on an open plane set](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/upper-circle-means-and-removal-on-the-zero-set/harmonic-majorants-on-closed-discs.md)
- [Least upper bound of a subset](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Pointwise smooth majorants for extended-valued plurisubharmonic data](../../complex-hessian/smooth-majorants-of-plurisubharmonic-functions/pointwise-smooth-majorants-for-extended-valued-data.md)
- [A C² plurisubharmonic function has semipositive complex Hessian](../../complex-hessian/line-tests-for-plurisubharmonicity/plurisubharmonic-implies-semipositive-hessian.md)
- [A semipositive complex Hessian makes a C² function plurisubharmonic](../../complex-hessian/line-tests-for-plurisubharmonicity/semipositive-hessian-implies-plurisubharmonic.md)
- [Local circle submeans characterize extended-real subharmonicity](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/upper-circle-means-and-removal-on-the-zero-set/local-circle-submean-test.md)
- [Boundary maximum principle for subharmonic functions](../../../../potential-theory/subharmonic-functions/subharmonic-boundary-maximum-principle.md): the boundary data need only give an upper limit bound.

## Expansion

Supply the pullback step of Exercise 2.4.27: identify the complex Hessian of the smooth composition on the parameter disc and justify passage to submeans on compact subdiscs for the regularizations of Theorem 2.4.10, including values of $-\infty$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=90), version 4.5 (December 9, 2026), §1.4, Definition 1.4.5, p. 34 (closed disc and boundary image); §2.5, opening paragraph, p. 90, and proof of Theorem 2.5.2, p. 91 (disc pullback and boundary estimate).
- Same book, §2.4, Definitions 2.4.1 and 2.4.8, pp. 78 and 83–84 (subharmonic and plurisubharmonic functions), Propositions 2.4.3(ii) and 2.4.4, p. 81 (submeans and maximum principle), Proposition 2.4.9 and Theorem 2.4.10, pp. 85–87 (Hessian criterion and regularization). Corollary 2.4.11, p. 88, states the general pullback result; its proof is assigned in Exercise 2.4.27 on that page.
