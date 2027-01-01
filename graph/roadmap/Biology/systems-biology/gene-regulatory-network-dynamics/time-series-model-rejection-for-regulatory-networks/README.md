# Time-series model rejection for regulatory networks

- [Pattern-matching rejection of regulatory network models](pattern-matching-rejection-of-regulatory-network-models.md)
- [Distance between model and data varieties for validation and selection of polynomial steady-state models](distance-between-model-and-data-varieties-for-steady-state-model-selection.md)
- [Augmented singular value test for a solvable linear system](augmented-singular-value-test.md)
- [Gaussian tail bound for the operator norm of a Hadamard product](gaussian-hadamard-tail-bound.md)

## Parameter-free rejection via differential invariants

Consider a polynomial or rational ODE model with inputs $u$, measured outputs $y$, hidden states and unknown parameters $p$. Suppose differential elimination of the hidden states gives a normalized input–output relation

$$
\sum_{i=1}^n c_i(p)\,\psi_i(t)=\xi(t).
$$

Here $\psi_i(t)$ and $\xi(t)$ evaluate polynomials in the signals $u,y$ and their time derivatives. The coefficients $c_i(p)$ are rational functions of the parameters, constant across samples; the coefficient of $\xi$ on the right is one. The test takes this relation as given.

At times $t_1,\ldots,t_m$, `dataMatrix` and `dataVector` record $A_{ji}=\psi_i(t_j)$ and $b_j=\xi(t_j)$. If the relation holds at every time, $A\kappa=b$ has the solution $\kappa=(c_i(p))_i$ (`solvable_of_invariant`). Several relations can be put in separate blocks of a block-diagonal system.

The rejection statistic is the $(n+1)$-st singular value of the observed matrix $[\tilde A,\tilde b]$, with derivatives estimated, for example, by Gaussian process regression. If it exceeds a known upper bound on $\|\tilde A-A\|+\|\tilde b-b\|$, no parameter choice fits the invariant. This can rule out a model without estimating its parameters. Failure to reject does not establish a fit, particularly when $A$ is nearly rank deficient. When $m\le n$ the statistic is always zero (`singularValue_augment_eq_zero_of_le`), so rejection requires $m>n$.

### Noise model

For noise level $\epsilon\in\mathbb R$ and fixed scales $C_A,C_b$ of the same shapes as $A,b$, the model is

$$
\tilde A-A=\epsilon C_A\circ Z_A,\qquad
\tilde b-b=\epsilon C_b\circ Z_b,
$$

where $\circ$ denotes entrywise multiplication. Within each of $Z_A$ and $Z_b$ the entries are independent standard normals; independence between the two arrays is not required. These are the conventions of `IsStdGaussianMatrix`, `IsHadamardNoise` and `IsHadamardNoiseVec`. When $m+n\ge 1$, the Gaussian bound applies separately to the scales $\epsilon C_A$ and $\epsilon C_b$, treating the latter as a one-column matrix. It does not justify replacing fixed scales by estimates from the same noisy data.

## Remarks

The source's claims beyond the statement above. For multiplicative noise on data $x$ observed as $\tilde x$, the source proposes a plug-in scale based on a first-order approximation. For an entry $A_{ij}=\phi_{ij}(x)$ it is $(C_A)_{ij}=\|\nabla\phi_{ij}(\tilde x)\circ\tilde x\|$, with the analogous choice for $b$ (arXiv:1603.09730v1, Section 4.1).

## Sources

- Heather A. Harrington, Kenneth L. Ho and Nicolette Meshkat, "A Parameter-Free Model Comparison Test Using Differential Algebra", *Complexity* 2019 (2019), 6041981, <https://doi.org/10.1155/2019/6041981>. Preprint version: arXiv:1603.09730v1 (2016), Section 2.4 (model rejection using differential invariants), Section 3.2 (augmented matrix theorem), Section 4.1 (noise model) and Theorem 4.1 (Hadamard tail bound), <https://doi.org/10.48550/arXiv.1603.09730>.
