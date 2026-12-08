# Hairer's regularity structure $(A, T, G)$

A regularity structure $\mathscr{T} = (A, T, G)$ generalizes Taylor polynomials to singular distributions by combining a locally finite bounded-below homogeneity index set $A$, a graded model space $T = \bigoplus_{\alpha \in A} T_\alpha$, and an upper-triangular structure group $G$ of re-expansion operators.

A **regularity structure** is a triple $\mathscr{T} = (A, T, G)$ consisting of:

1. an **index set** $A \subset \mathbb{R}$ that is bounded below ($\inf A > -\infty$), locally finite ($A \cap (-\infty, \gamma]$ is finite for every $\gamma \in \mathbb{R}$), and contains $0 \in A$;
2. a **model space** $T = \bigoplus_{\alpha \in A} T_\alpha$ graded by Banach spaces $(T_\alpha, \|\cdot\|_\alpha)$ (typically finite-dimensional), where $T_0 \cong \mathbb{R}$ is one-dimensional and spanned by a distinguished unit element $\mathbf{1} \in T_0$;
3. a **structure group** $G$ of continuous linear automorphisms $\Gamma : T \to T$ fixing the unit $\Gamma \mathbf{1} = \mathbf{1}$ and acting upper-triangularly with respect to the grading: for every $\Gamma \in G$, every $\alpha \in A$, and every $\tau \in T_\alpha$,

$$
\Gamma \tau - \tau \in T_{<\alpha} := \bigoplus_{\beta \in A,\, \beta < \alpha} T_\beta.
$$

The canonical **polynomial regularity structure** on $\mathbb{R}^d$ with scaling $\mathfrak{s} = (\mathfrak{s}_1, \dots, \mathfrak{s}_d) \in \mathbb{N}_{>0}^d$ has $A = \mathbb{N}$, $T = \mathbb{R}[X_1, \dots, X_d]$ graded by scaled degree $|k|_{\mathfrak{s}} = \sum_{i=1}^d \mathfrak{s}_i k_i$, and $G = (\mathbb{R}^d, +)$ acting by binomial translation $\Gamma_h X^k = (X + h)^k$. For singular SPDEs, $T$ adjoins formal symbols representing the noise $\Xi$, convolution $\mathcal{I}(\cdot)$, and iterated products, extending the polynomial structure into negative homogeneities.

## Depends on

- [The full derivative of a distribution](../../../../Analysis/distributions/distributional-derivatives/exists-fderiv-distribution.md)

## Proof depends on

- [The full derivative of a distribution](../../../../Analysis/distributions/distributional-derivatives/exists-fderiv-distribution.md)

## Sources

- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, Section 2.1, Definition 2.1, [Springer](https://doi.org/10.1007/s00222-014-0505-4).
- P. K. Friz and M. Hairer, *A Course on Rough Paths: With an Introduction to Regularity Structures*, 2nd ed., Universitext, Springer (2020), Chapter 13, Definition 13.1, [Springer](https://doi.org/10.1007/978-3-030-41556-3).
