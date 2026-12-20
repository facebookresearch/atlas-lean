# Optimal control of nonlocal crowd continuity equations

This node covers optimal control problems for crowd models given by continuity equations with nonlocal velocity, such as choosing the initial distribution of a crowd to keep its density below a threshold in a given region, and what a full treatment of existence of optimal controls and of first-order optimality conditions would contain.

The one settled result the node rests on is a necessary optimality condition of Colombo, Herty and Mercier. On $\mathbb{R}^2$ they consider $\partial_t \rho + \operatorname{div}(\rho\, V(\rho)) = 0$ with the nonlocal velocity $V(\rho) = v(\rho * \eta)\, \vec{v}(x)$, where $\eta \in C_c^2(\mathbb{R}^2; [0, 1])$ has support in $B(0, 1)$ and $\|\eta\|_{L^1} = 1$, and $\vec{v}$ is a given field of directions. They take a threshold $\hat{\rho}$, a function $f \in C^{1,1}(\mathbb{R}; [0, \infty))$ with $f = 0$ on $[0, \hat{\rho}]$ and $f > 0$, $f' > 0$ on $(\hat{\rho}, \infty)$, a smooth approximation $\psi$ of the characteristic function of a compact set $\Omega$ with nonempty interior, and the cost

$$
J(\rho_o) = \int_0^T \!\! \int_{\mathbb{R}^2} f\bigl(S_t \rho_o(x)\bigr)\, \psi(t, x)\, dx\, dt,
$$

where $S_t$ is the solution semigroup. **Theorem 4.2** states: under the hypotheses 1.–3. of their Proposition 4.1 on $v$, $\vec{v}$ and $\eta$, if $\rho_o \in W^{1,\infty} \cap W^{2,1}$ minimizes $J$, then $\int f'(S_t \rho_o)\, \Sigma_t^{\rho_o}(r_o)\, \psi(t, x)\, dx = 0$ for every $r_o \in W^{1,\infty} \cap W^{2,1}$, where $\Sigma_t^{\rho_o}$ is the derivative of $S_t$ at $\rho_o$ (their condition (2.7)). The control is the initial datum.

**Status.** As of 2011, Colombo, Herty and Mercier note for this pedestrian example that their condition (A) "is unphysical, for it does not allow any increase in the crowd density. Hence, for this example we have only a local in time solution by Theorem 2.2" (Section 4).

## Remarks

The source's claims beyond the statement above. Colombo, Garavello and Lécureux-Mercier, after their stability theorem for their crowd model: "Thanks to these stability results, several control problems can be proved to admit a solution through a direct application of Weierstraß Theorem. A possible standard application could be the minimization of the evacuation time from a given room." (Section 2, after Theorem 2.4). The source states this without a proof.

## Depends on

- [Nonlocal scalar conservation law with convolution-dependent velocity](nonlocal-scalar-conservation-law.md)
- [Existence, uniqueness and mass conservation for the Colombo–Garavello–Lécureux-Mercier crowd model](well-posedness-of-colombo-garavello-lecureux-mercier-model.md)

## Proof depends on

- [Nonlocal scalar conservation law with convolution-dependent velocity](nonlocal-scalar-conservation-law.md)
- [Existence, uniqueness and mass conservation for the Colombo–Garavello–Lécureux-Mercier crowd model](well-posedness-of-colombo-garavello-lecureux-mercier-model.md)

## Expansion

A full expansion would split this node into pages for: (1) the local well-posedness of $\partial_t \rho + \operatorname{div}(\rho V(\rho)) = 0$ and the differentiability of its semigroup with respect to the initial datum (Colombo–Herty–Mercier, Section 2); (2) the necessary optimality condition above, as a theorem page; (3) existence of minimizers of evacuation-type costs over compact sets of initial data or preferred paths, once a source states and proves it; and (4) control problems for the [transport equation with source](transport-equation-with-source-generalized-wasserstein.md) of Piccoli and Rossi, whose nonnegative source term adds mass.

## Sources

- [R. M. Colombo, M. Herty, and M. Mercier, Control of the continuity equation with a non local flow, *ESAIM Control Optim. Calc. Var.* 17 (2011), 353–379](https://doi.org/10.1051/cocv/2010007), Section 2.3, Proposition 2.13 and condition (2.7), and Section 4: eqs. (4.10)–(4.12), Proposition 4.1 and Theorem 4.2 (numbering of arXiv:0902.2623v1).
- [R. M. Colombo, M. Garavello, and M. Lécureux-Mercier, A class of nonlocal models for pedestrian traffic, *Math. Models Methods Appl. Sci.* 22 (2012), 1150023](https://doi.org/10.1142/S0218202511500230), Section 2, remark after Theorem 2.4 (numbering of arXiv:1104.2985v2).
