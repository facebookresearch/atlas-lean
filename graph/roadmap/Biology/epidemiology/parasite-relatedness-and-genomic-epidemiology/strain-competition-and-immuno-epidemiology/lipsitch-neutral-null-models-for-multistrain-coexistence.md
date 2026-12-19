# Lipsitch et al. no coexistence for free: neutral null models for multistrain pathogens

In a multistrain model in which identical strains differ only in label, so that every infected density evolves as $\dot I_i=I_i\,g(I,Z)$ with $I=\sum_jI_j$ and the other state variables $Z$ depend only on $(I,Z)$, strain frequencies are constant and each one-strain endemic state lifts to a simplex of non-isolated equilibria.

Let the state space of the multistrain model be $\mathbb{R}^n_{\ge 0}\times\mathcal{Z}$ with $n\ge 2$, $\mathcal{Z}\subset\mathbb{R}^d$ closed, infected densities $(I_1,\dots,I_n)$ and remaining variables $Z$ (susceptible, recovered and other classes), and dynamics $\dot I_i=I_i\,g(I,Z)$, $\dot Z=H(I,Z)$, where $I=\sum_iI_i$ and $g$, $H$ are locally Lipschitz; this is the neutral structure of SIS, SIR and SIRS models with identical strains and complete strain-transcending immunity. The aggregate $(I,Z)$ then solves the one-strain model $\dot I=I\,g(I,Z)$, $\dot Z=H(I,Z)$ on $\mathbb{R}_{\ge 0}\times\mathcal{Z}$.

**Theorem (Lipsitch, Colijn, Cohen, Hanage and Fraser, 2009).** Under the hypotheses above, along every solution with $I(0)>0$ the frequencies $f_i=I_i/I$ are constant, and if $(I^*,Z^*)$ is an equilibrium of the one-strain model with $I^*>0$, then

$$
\mathcal{E}=\Bigl\{(f_1I^*,\dots,f_nI^*,Z^*):\ f_i\ge 0,\ \textstyle\sum_if_i=1\Bigr\}
$$

is a set of equilibria of the multistrain model contained in its state space; consequently no equilibrium in $\mathcal{E}$ is isolated, hence none is asymptotically stable, and asymptotically stable coexistence of identical strains requires a model outside this neutral structure.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Aggregation property and equal per-capita growth for neutral multistrain models.
2. Constancy of strain frequencies from $\frac{d}{dt}\ln(I_i/I_j)=0$.
3. Lifting of one-strain endemic equilibria to a simplex of equilibria and failure of asymptotic stability.

## Sources

- [M. Lipsitch, C. Colijn, T. Cohen, W. P. Hanage and C. Fraser, *No coexistence for free: Neutral null models for multistrain pathogens*, Epidemics 1 (2009), 2-13](https://doi.org/10.1016/j.epidem.2008.07.001)
