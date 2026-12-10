# Rectangular partition of a PADE model

This page defines the rectangular partition of the state space of a piecewise-affine differential equation (PADE) model of a genetic regulatory network. The partition is built from the thresholds and focal values of the variables. The page also describes how the interval-valued regulation functions behave on the domains of this partition.

**Model.** A piecewise-affine differential equation (PADE) model of a genetic regulatory network with concentrations $x \in \Omega \subset \mathbb{R}_{\ge 0}^n$ has the form

$$\dot x_i = \sum_{l \in L_i} \kappa_{il}\, b_{il}(x) - \gamma_i x_i, \qquad i = 1, \dots, n,$$

with synthesis constants $\kappa_{il} > 0$, degradation constants $\gamma_i > 0$, and regulation functions $b_{il}(x) \in \{0, 1\}$ that are Boolean combinations of step functions $s^+(x_j, \theta_j) = 1$ if $x_j > \theta_j$ and $0$ if $x_j < \theta_j$, with $s^- = 1 - s^+$. At thresholds the step functions are replaced by the interval extension $S^\pm(\theta_j, \theta_j) = [0, 1]$, turning the system into a differential inclusion (Filippov solutions). Away from the threshold, $S^\pm$ takes the value $[1,1]$ where $s^\pm = 1$ and $[0,0]$ where $s^\pm = 0$. Replacing each step function in $b_{il}$ by its extension gives the interval-valued regulation function $B_{il}(x) \in \{[0,0],[0,1],[1,1]\}$. The $i$-th component of the vector field is $F_i(x) = \sum_{l \in L_i} \kappa_{il} B_{il}(x) - \gamma_i x_i$, evaluated in interval arithmetic. Its sign pattern is $\mathrm{sign}(F_i(x)) = \{\mathrm{sign}(a) : a \in F_i(x)\} \subseteq \{-1, 0, 1\}$.

**Definition.** Let $\Theta_i = \{\theta_{ij}\}$ be the thresholds of $x_i$ and $\Lambda_i = \{\sum_{l \in B} \kappa_{il} / \gamma_i : B \subseteq L_i\}$ its **focal values**. The hyperplanes $x_i = c$, $c \in \Theta_i \cup \Lambda_i$, define a rectangular partition $\mathcal{D}$ of $\Omega$ into domains (open boxes and their lower-dimensional faces). In each domain $D$ the interval-valued regulation functions are constant, $B_{il}(x) = B_{il}(D)$, so every component of the vector field has a constant sign pattern on $D$.

## Expansion

Inside an open box every regulator is strictly above or below each threshold, so the dynamics is linear with a single attracting point (the focal point $\sum_l \kappa_{il} b_{il} / \gamma_i$ in each coordinate), and each $x_i$ moves monotonically toward it. This is why focal values must be added to the partition to freeze derivative signs.

## Sources

- G. Batt, M. Page, I. Cantone, G. Goessler, P. Monteiro, H. de Jong, "Efficient parameter search for qualitative models of regulatory networks using symbolic model checking", Bioinformatics (2010), Section 3.1 (credited there to Batt et al., 2008), <https://doi.org/10.1093/bioinformatics/btq387> (PMC2935427).
