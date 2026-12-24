# Recurrence coefficients for the generalized Charlier weight on the nonnegative integers

Let $a>0$ and $\beta>0$ be real. Give each nonnegative integer $k$ the weight

$$
w_k=\frac{a^k}{(\beta)_k\,k!},\qquad (\beta)_k=\prod_{j=0}^{k-1}(\beta+j),\qquad (\beta)_0=1.
$$

Let $P_n$ be the monic polynomial of degree $n$ in the orthogonal family for these weights, so $\sum_{k\ge0}P_n(k)P_m(k)w_k=0$ for $m\ne n$. With $P_{-1}=0$ and $P_0=1$, denote the recurrence coefficients by $b_n$ and $r_n=a_n^2$:

$$
xP_n(x)=P_{n+1}(x)+b_nP_n(x)+r_nP_{n-1}(x)\qquad(n\ge0).
$$

These coefficients satisfy

$$
\begin{aligned}
b_n+b_{n-1}-n+\beta&=\frac{a\,n}{r_n} &&(n\ge1),\\
(r_{n+1}-a)(r_n-a)&=a(b_n-n)(b_n-n+\beta-1) &&(n\ge0).
\end{aligned}
$$

The initial values, with $I_\nu$ denoting the modified Bessel function of the first kind of order $\nu$, are

$$
r_0=0,\qquad b_0=\sqrt a\,\frac{I_\beta(2\sqrt a)}{I_{\beta-1}(2\sqrt a)}.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) and [Formally orthogonal polynomial family](../../favard-s-theorem/is-formally-orthogonal.md), for monic real polynomials with orthogonality given by the discrete weighted sum.
- [Rising factorial](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/rising.md), for the factor $(\beta)_k$ in the mass at $k$.
- [Favard's theorem, forward direction](../../favard-s-theorem/favard-forward.md), for the monic three-term recurrence with nonzero backward coefficient for $n\ge1$.
- Smet–Van Assche, Theorem 2.1 (v1, pp. 6–7), for the modified Bessel function at the real orders occurring in the initial value.

## Proof depends on


- [Abel summation by parts](../../../../Combinatorics/riordan-arrays-transforms/sequence-transforms/hypersequences/sum-mul-eq-hypersequence-one-mul-add-sum.md), for the finite summation-by-parts step. Smet–Van Assche use the discrete Pearson identity (2.2), the vanishing boundary weight at $-1$ and summation by parts to get the forward-difference relation (2.5) in Lemma 1 (v1, pp. 4–5).
- Smet–Van Assche, (2.6)–(2.18) (v1, pp. 6–8): compatibility of (2.4) with (2.5) gives coefficient identities; the low-degree identities fix the constants when these relations are summed.
- Smet–Van Assche, proof of Theorem 2.1, (2.19) and its surrounding moment evaluations (v1, pp. 8–9): the first moment divided by the zeroth gives $b_0$, and the Pearson identity supplies the second moment used in (2.9).
- [Pearson identity for the generalized Charlier lattice weight](single-lattice-pearson-identity.md)
- [Two-term forward difference of monic generalized Charlier polynomials](single-lattice-forward-difference.md)
- [Trailing coefficient in the generalized Charlier forward difference](single-lattice-difference-coefficient.md)
- [Bessel evaluation of the zeroth and first generalized Charlier moments](single-lattice-bessel-moments.md)

## Expansion

For (2.8), derive the compatibility identity (2.12), substitute the explicit trailing coefficient (2.14), and sum the resulting unnumbered identity $(b_n-b_{n-2}-1)/a=n/r_n-(n-1)/r_{n-1}$ on p. 7, starting at $n=2$ and using the degree-one base identity (2.6). For (2.9), derive (2.15), $na(b_n-b_{n-1}-1)=r_n(r_{n-1}-r_{n+1})$, by substituting (2.14) into the compatibility identity (2.11). Use (2.15) together with (2.8) to obtain the telescoping identities (2.16)–(2.17) and combine them into (2.18). Use the Pearson identity to prove $m_2=am_0-(\beta-1)m_1$, and evaluate $r_1=m_2/m_0-(m_1/m_0)^2$ to fix the constant and verify the case $n=0$. For the initial coefficients, use $r_0=0$ as the recurrence convention and derive $b_0=m_1/m_0$ from degree-one orthogonality before substituting the linked Bessel moment evaluations to obtain (2.19).

## Sources

- Christophe Smet and Walter Van Assche, [*Orthogonal polynomials on a bi-lattice*](https://doi.org/10.1007/s00365-011-9145-8), *Constructive Approximation* **36** (2012), no. 2, 215–242. Locators for [arXiv:1101.1817v1](https://arxiv.org/abs/1101.1817v1): lattice weight, orthogonality and recurrence (2.1)–(2.4), p. 4; Lemma 1, p. 5; Theorem 2.1, (2.8)–(2.9) and initial data, pp. 6–7; proof, pp. 7–9.
