# Characteristic equation of the delayed Wilson–Cowan connectome at a uniform equilibrium

Consider the [delayed Wilson–Cowan connectome](wilson-cowan-connectome-with-conduction-delays.md) with
uniform inputs $P_k = P$ and $Q_k = Q$ and with constant row sums $\sum_{j=1}^N C_{kj} = c_0$ for every
$k$. Let $(E^*, I^*) \in \mathbb{R}^2$ satisfy

$$
E^* = S_E\bigl((c_{EE} + \kappa c_0)E^* - c_{EI} I^* + P\bigr), \qquad I^* = S_I(c_{IE} E^* - c_{II} I^* + Q),
$$

let $s_E$ and $s_I$ be the derivatives of $S_E$ and $S_I$ at these two arguments, and put

$$
a = \frac{c_{EE} s_E - 1}{\tau_E}, \quad b = -\frac{c_{EI} s_E}{\tau_E}, \quad c = \frac{c_{IE} s_I}{\tau_I}, \quad d = -\frac{c_{II} s_I + 1}{\tau_I}, \quad g = \frac{\kappa s_E}{\tau_E}.
$$

1. The constant function $E_k = E^*$, $I_k = I^*$ is a solution. The linearization of the system at it is
   $x_k'(t) = a x_k(t) + b y_k(t) + g \sum_j C_{kj} x_j(t - \tau_{kj})$, $y_k'(t) = c x_k(t) + d y_k(t)$.
2. For $\lambda \in \mathbb{C}$, the linearization has a solution $e^{\lambda t}(u, v)$ with $(u, v) \in \mathbb{C}^{2N}$
   nonzero if and only if $\chi(\lambda) = 0$, where, with $C(\lambda) = (C_{kj} e^{-\lambda \tau_{kj}})_{k,j}$,

    $$
    \chi(\lambda) = \det\begin{pmatrix} (\lambda - a) I_N - g\, C(\lambda) & -b I_N \\ -c I_N & (\lambda - d) I_N \end{pmatrix}.
    $$

3. If all delays are equal to $\tau$ and $\mu_1, \dots, \mu_N$ are the complex eigenvalues of $C$, repeated
   by algebraic multiplicity, then

    $$
    \chi(\lambda) = \prod_{m=1}^N \Bigl((\lambda - a)(\lambda - d) - bc - g \mu_m e^{-\lambda \tau}(\lambda - d)\Bigr).
    $$

    One of the $\mu_m$ is $c_0$; its factor is the characteristic function of the perturbations that are equal in
    all regions.

## Expansion

A good expansion adds a page for the linearized stability principle for delay differential equations: the
equilibrium is locally exponentially stable when every root of $\chi$ has negative real part, and unstable
when some root has positive real part.

## Depends on

- [Wilson–Cowan connectome with conduction delays](wilson-cowan-connectome-with-conduction-delays.md)

## Proof depends on

None.

## Informally uses

- [Eigenmode block-diagonalization of a diffusively coupled Wilson–Cowan network](wilson-cowan-network-eigenmode-block-diagonalization.md), for the analogous reduction to regional eigenmodes with diffusive
  coupling and without delay

## Sources

- The result is derived here for the equations of the linked definition page.
