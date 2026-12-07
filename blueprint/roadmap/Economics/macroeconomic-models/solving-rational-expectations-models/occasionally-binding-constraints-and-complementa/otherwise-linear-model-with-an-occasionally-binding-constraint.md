# Otherwise linear model with an occasionally binding constraint

Let $A, B, C \in \mathbb{R}^{n\times n}$ and $\mu \in \mathbb{R}^n$. Write $x_{1,t}$ for the first entry of $x_t \in \mathbb{R}^n$, $A_{1,\cdot}$, $B_{1,\cdot}$, $C_{1,\cdot}$, $I_{1,\cdot}$ for the first rows of
$A$, $B$, $C$ and the identity, $A_{-1,\cdot}$, $B_{-1,\cdot}$, $C_{-1,\cdot}$ for the remaining rows, and $I_{\cdot,1}$ for the first column of the identity.

**Linear problem** (the source's Problem 1). Given $x_0 \in \mathbb{R}^n$, find $x_t \in \mathbb{R}^n$, $t \ge 1$, with $x_t \to \mu$ and, for all $t \ge 1$,

$$0 = A(x_{t-1} - \mu) + B(x_t - \mu) + C(x_{t+1} - \mu) .$$

**Shocks.** A linear model

$$0 = \hat A(\hat x_{t-1} - \hat\mu) + \hat B(\hat x_t - \hat\mu) + \hat C(\hat x_{t+1} - \hat\mu) + \hat D\varepsilon_t$$

with shocks $\varepsilon_t = 0$ for $t > S$ is of this form once $(\varepsilon_{t+1}, \dots, \varepsilon_{t+S})$ is stacked into the state, with the initial condition $x_0 = (\hat x_0, \varepsilon_1, \dots, \varepsilon_S)$, as in the source.
The assumptions below refer to the stacked system.

- **Assumption 1.** For every $x_0$ the linear problem has a unique solution, of the form $x_t = (I - F)\mu + Fx_{t-1}$, where
    $0 = A + BF + CF^2$, $F = -(B + CF)^{-1}A$, and the eigenvalues of $F$ lie strictly inside the unit circle.

- **Assumption 2.** $\det(A + B + C) \ne 0$.
- **Assumption 3.** $\mu_1 > 0$.

**Problem with the bound** (Problem 2). Given $x_0$, find $T \in \mathbb{N}$ and $x_t$, $t \ge 1$, such that $x_t \to \mu$, $x_{1,t} > 0$ for all $t > T$, and, for all $t \ge 1$,

$$x_{1,t} = \max\bigl\{0,\ f_t\bigr\},\qquad 0 = A_{-1,\cdot}(x_{t-1} - \mu) + B_{-1,\cdot}(x_t - \mu) + C_{-1,\cdot}(x_{t+1} - \mu),$$

where

$$f_t = I_{1,\cdot}\mu + A_{1,\cdot}(x_{t-1} - \mu) + (B_{1,\cdot} + I_{1,\cdot})(x_t - \mu) + C_{1,\cdot}(x_{t+1} - \mu) .$$

This is the main text's equation (3), $i_t = \max\{0, f(x_{t-1}, x_t, x_{t+1}, \varepsilon_t)\}$, with $i_t = x_{1,t}$. A path $(x_t)$ is a *solution to the model with
the bound* if $(T, x)$ solves Problem 2 for some $T$. Under Assumption 3 this holds for every convergent path satisfying the two equations, since
$x_{1,t} \to \mu_1 > 0$, as the source notes; such a solution eventually escapes the bound.

**Problem with news** (Problem 3). Given $T \ge 1$, $x_0$ and a forcing path $y = (y_1, \dots, y_T)' \in \mathbb{R}^T$, find $x_t$, $t \ge 1$, with $x_t \to \mu$
and, for all $t \ge 1$,

$$x_{1,t} = f_t + y_t,\qquad 0 = A_{-1,\cdot}(x_{t-1} - \mu) + B_{-1,\cdot}(x_t - \mu) + C_{-1,\cdot}(x_{t+1} - \mu),$$

with $y_t = 0$ for $t > T$. This is the main text's equation (4), $i_t = f(\dots) + y_t$, with $y_t$ exogenous. (The source writes the forcing path as an
augmented state $y_{i,t}$ with $y_{i,t} = y_{i+1,t-1}$; $y_t$ above is its $y_{t,0}$.)

**Definition 1 (y, q, M).** Fix $T \ge 1$ and $x_0$.

- $y = (y_1, \dots, y_T)'$ is the path of the forcing variable.
- $q \in \mathbb{R}^T$ is $(x_{1,1}, \dots, x_{1,T})'$ for the solution of the linear problem: the path of $x_{1,t}$ without the bound or the forcing process.
- $M \in \mathbb{R}^{T\times T}$ has entries $M_{t,k} = x^{(k)}_{1,t} - \mu_1$, where $x^{(k)}$ solves the problem with news for $x_0 = \mu$ and $y$ the $k$-th unit vector: its
    $k$-th column is the response of $x_{1,t}$, $t \le T$, to a forcing term anticipated $k - 1$ periods ahead.

**Definition 3 (sequential radius).** By linearity, for each $T \ge 1$ there are $q_0 \in \mathbb{R}^T$ and matrices $Q_x, Q_1, Q_2, \dots$ with $T$ rows such that

$$q = q_0 + Q_x\hat x_0 + \sum_{t\ge1}Q_t\varepsilon_t$$

for every initial state $\hat x_0$ and every shock path with finitely many nonzero terms. The model's *sequential radius is at least $T$* if the matrix
$[Q_x, Q_1, \dots, Q_S]$ has rank $T$ for some $S \ge 0$; it is *infinite* if it is at least $T$ for every $T \ge 1$.

The main text defines $q$ as $i(0)$ and the $k$-th column of $M$ as $\partial i(y)/\partial y_k$ at $y = 0$, where $i(y)$ is the first $T$ elements of the path
of $i_t$ under the forcing path $y$. Appendix D.2 gives $M$ by the entries above, its equation (6), and the representation $i(y) = q + My$, its equation (7).

## Depends on

None.

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Section 3, equations (3)–(4) and Definition 1 (manuscript pp.12–14), and Section 4, Definition 3 with the representation of $q$ before it (manuscript pp.16–17), and from the author-hosted online appendix accompanying it, Appendix D.1, Problems 1–3 and Assumptions 1–3, and Appendix D.2, equation (6) (appendix pp.17–20).
