# Equilibria of the separated rate equation

This page concerns the equilibria of the rate equation of multiplicatively interacting point processes when constant-rate Poisson inputs are separated from the recurrent population. It asks what form every equilibrium takes and where the interior equilibrium lies.

**Setting.** Let $A$ index neurons and let $W = (w_{aa'})$ be a positive coupling matrix. Neuron $a$ fires as a Cox process with rate $\lambda_a(t) = \lambda_a(0)\exp\bigl(\sum_{a' \in A} N_{a'}(t^-)\log w_{aa'}\bigr)$, where $N_{a'}(t)$ counts the spikes of neuron $a'$ up to time $t$. Write $\ell_{aa'} = \log w_{aa'}$ and $\mathcal{L} = (\ell_{aa'})$. Following the source, the rate equation is *defined* as the Lotka–Volterra-type system

$$
\dot y_a = y_a \sum_{a' \in A} \ell_{aa'}\, y_{a'}, \qquad y_a(0) = \mathbb{E}\lambda_a(0),
$$

for approximate expected rates $y_a(t)$. It comes from the equation for the expected rates $\mathbb{E}\lambda_a$ when $w_{aa'} - 1$ is replaced with $\ell_{aa'}$ and covariances are neglected.

Separating constant-rate Poisson inputs $P \subset A$ from the recurrent population $R$ of the other units gives

$$
\dot y_r = y_r\bigl((\mathcal{L}_R y)_r + (\mathcal{L}_P i)_r\bigr), \qquad r \in R.
$$

The inputs have $\ell_{pa'} = 0$ for all $a' \in A$ and constant rates $i_p = y_p(0)$. Here $y = (y_r)_{r \in R}$ and $i = (i_p)_{p \in P}$. The matrix $\mathcal{L}_R = (\ell_{rs})_{r, s \in R}$ is the principal submatrix of $\mathcal{L}$ on $R$. The matrix $\mathcal{L}_P = (\ell_{rp})_{r \in R,\, p \in P}$ is the block of $\mathcal{L}$ that couples the inputs to the recurrent units.

An equilibrium is a point $y$ where the right-hand side vanishes for every $r \in R$. It is interior when $y_r \neq 0$ for every $r$. For $S \subseteq R$, $(\mathcal{L}_R)_{SS}$ is the principal submatrix of $\mathcal{L}_R$ with rows and columns in $S$. The vectors $y_S$ and $(\mathcal{L}_P i)_S$ are the restrictions of $y$ and $\mathcal{L}_P i$ to the coordinates in $S$.

**Proposition.** Every equilibrium has, for each $r$, either $y_r = 0$ or $(\mathcal{L}_R y + \mathcal{L}_P i)_r = 0$; with $\mathcal{L}_R$ invertible, the interior equilibrium is $y = -\mathcal{L}_R^{-1}\mathcal{L}_P i$, which need not be positive.

This corrects Proposition 4.5 of the source, which prints "If $\mathcal L_R$ is invertible, then Equation (4.1) has $2^{|A|}$ critical points", after "we either have $y_r=0$ or $y_r=-(\mathcal L^{-1}_R\mathcal L_P i)_r$". On a face where the coordinates outside a set $S \subseteq R$ vanish, the others solve $(\mathcal{L}_R)_{SS}\,y_S = -(\mathcal{L}_P i)_S$. In general, this solution is not the restriction of $-\mathcal{L}_R^{-1}\mathcal{L}_P i$. Its matrix, a principal submatrix of $\mathcal{L}_R$, can be singular even when $\mathcal{L}_R$ is invertible. So the number of equilibria is not $2^{|A|}$ in general.

## Proof sketch

Each component of the right-hand side is the product of $y_r$ and the bracket $(\mathcal{L}_R y + \mathcal{L}_P i)_r$, so one of the two factors must vanish. The equation has the replicator or Lotka–Volterra form, so its faces $\{y_r = 0\}$ are invariant and its equilibria are found face by face. On the interior, all brackets vanish, so $\mathcal{L}_R y = -\mathcal{L}_P i$.

## Sources

- Stefano Cardanobile and Stefan Rotter, "Multiplicatively interacting point processes and applications to neural modeling", *Journal of Computational Neuroscience* 28 (2010), 267–284, <https://doi.org/10.1007/s10827-009-0204-0>. Preprint version: arXiv:0904.1505v3 (2009), Proposition 4.5 (Section 4.1), <https://doi.org/10.48550/arXiv.0904.1505>.
