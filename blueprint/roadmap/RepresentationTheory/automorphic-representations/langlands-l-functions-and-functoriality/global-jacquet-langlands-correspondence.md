# Global Jacquet–Langlands correspondence between inner forms of GLₙ

For a central division algebra $D$ of degree $n$ over a number field $K$, there is a global Jacquet–Langlands correspondence from automorphic representations of $D^\times(\mathbb{A}_K)$ to automorphic representations of $\mathrm{GL}_n(\mathbb{A}_K)$.

Let $K$ be a number field and let $D$ be a central division algebra of degree $n \ge 2$ over $K$ (more generally, $G' = \mathrm{GL}_m(D')$ with $m d' = n$). Let $S_D$ be the finite nonempty set of places of $K$ at which $D_v = D \otimes_K K_v$ is not split (i.e. $D_v \not\cong M_n(K_v)$); for every $v \notin S_D$, fix an isomorphism $D_v^\times \cong \mathrm{GL}_n(K_v)$.

**Theorem (Global Jacquet–Langlands correspondence: Jacquet–Langlands for $n = 2$; Badulescu for general $n$).** There is a global Jacquet–Langlands correspondence from the automorphic representations of $D^\times(\mathbb{A}_K)$ to those of $\mathrm{GL}_n(\mathbb{A}_K)$.

## Expansion

The precise form of the correspondence below is stated in Jacquet–Langlands (LNM 114, Theorem 16.1) and Badulescu (2008, Theorem 5.1) but is not settled by a source checked at review, so it is kept out of the statement:

1. **Case $n = 2$ (quaternion division algebra $D$ over $K$).** There is an injective map $\mathbf{JL}$ from the set of isomorphism classes of infinite-dimensional (i.e. non-one-dimensional) irreducible automorphic representations $\pi' = \bigotimes'_v \pi'_v$ occurring in $L^2(D^\times(K) \backslash D^\times(\mathbb{A}_K), \omega)$ (varying over unitary idele class central characters $\omega$) onto the set of isomorphism classes of unitary cuspidal automorphic representations $\pi = \bigotimes'_v \pi_v$ of $\mathrm{GL}_2(\mathbb{A}_K)$ such that $\pi_v$ is essentially square-integrable for every place $v \in S_D$, uniquely determined by:
   - $\pi_v \cong \pi'_v$ for every $v \notin S_D$;
   - $\pi_v \cong \mathrm{JL}_v(\pi'_v)$ for every $v \in S_D$.

   Moreover, multiplicity one holds for $D^\times(\mathbb{A}_K)$, and $L(s, \mathbf{JL}(\pi')) = L(s, \pi')$.
2. **General degree $n \ge 2$ (Badulescu).** There is an injective map $\mathbf{JL}$ from the discrete automorphic spectrum of $D^\times(\mathbb{A}_K)$ into the discrete automorphic spectrum of $\mathrm{GL}_n(\mathbb{A}_K)$ whose image consists of all discrete automorphic representations $\pi$ of $\mathrm{GL}_n(\mathbb{A}_K)$ compatible with $D$ at every $v \in S_D$ (in particular, all cuspidal representations $\pi$ whose local component $\pi_v$ is essentially square-integrable at every place $v \in S_D$), matching local components at all $v \notin S_D$ and via the extended local transfer $|\mathrm{LJ}_v|$ at $v \in S_D$.

Break into: (1) matching of test functions $f \in C_c^\infty(\mathrm{GL}_n(K_v))$ and $f' \in C_c^\infty(D_v^\times)$ with equal regular elliptic orbital integrals and vanishing non-elliptic orbital integrals; (2) comparison of the simple Selberg / Arthur–Selberg trace formulas for $D^\times(\mathbb{A}_K)$ (compact modulo center) and $\mathrm{GL}_n(\mathbb{A}_K)$; (3) isolation of individual global representations via strong multiplicity one for $\mathrm{GL}_n$; (4) deduction of the local–global compatibility $\pi_v = \mathrm{JL}_v(\pi'_v)$ at $v \in S_D$ and multiplicity one for $D^\times$; and (5) Badulescu's extension to residual (Speh) representations.

## Depends on

- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for restricted tensor-product decompositions of global representations
- [Strong multiplicity one for GLₙ](../automorphic-representations-of-gl-n/strong-multiplicity-one-for-gl-n.md), for strong multiplicity one on $\mathrm{GL}_n$
- [Mœglin–Waldspurger classification of the discrete spectrum of GLₙ](../automorphic-representations-of-gl-n/moeglin-waldspurger-classification-of-the-discrete-spectrum.md), for the Mœglin–Waldspurger description of the discrete spectrum of $\mathrm{GL}_n$

## Proof depends on

- [Strong multiplicity one for GLₙ](../automorphic-representations-of-gl-n/strong-multiplicity-one-for-gl-n.md), for separating global representations using Hecke eigenvalues outside $S_D$
- [Mœglin–Waldspurger classification of the discrete spectrum of GLₙ](../automorphic-representations-of-gl-n/moeglin-waldspurger-classification-of-the-discrete-spectrum.md), for classifying the discrete-spectrum image on $\mathrm{GL}_n(\mathbb{A}_K)$

## Sources

- P. Sarnak, "Notes on the generalized Ramanujan conjectures", in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4, AMS, 2005, 659–685, §2.
- H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Math. 114, Springer, 1970, Chapter III, §16, Theorem 16.1 ([DOI](https://doi.org/10.1007/BFb0058988)).
- A. I. Badulescu, "Global Jacquet–Langlands correspondence, multiplicity one and classification of automorphic representations", Invent. Math. 172 (2008), 383–438, Theorem 5.1 ([DOI](https://doi.org/10.1007/s00222-007-0104-8)).
- S. S. Gelbart, *Automorphic Forms on Adele Groups*, Princeton University Press, 1975, Chapter 10, Theorem 10.5 ([DOI](https://doi.org/10.1515/9781400881611)).
