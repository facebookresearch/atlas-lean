# The n-site phosphorylation network

Let $n$ be a positive integer. For each $i=0,\dots,n-1$, the $n$-site phosphorylation network has the reactions

$$
S_i+E \xrightarrow{k_{\mathrm{on}_i}} ES_i,\qquad
ES_i \xrightarrow{k_{\mathrm{off}_i}} S_i+E,\qquad
ES_i \xrightarrow{k_{\mathrm{cat}_i}} S_{i+1}+E,
$$

$$
S_{i+1}+F \xrightarrow{l_{\mathrm{on}_i}} FS_{i+1},\qquad
FS_{i+1} \xrightarrow{l_{\mathrm{off}_i}} S_{i+1}+F,\qquad
FS_{i+1} \xrightarrow{l_{\mathrm{cat}_i}} S_i+F.
$$

All $6n$ reaction rates are strictly positive; their vector is denoted by $\kappa\in\mathbb{R}_{>0}^{6n}$. The $3n+3$ species are ordered as

$$
S_0,\dots,S_n,\quad ES_0,\dots,ES_{n-1},\quad FS_1,\dots,FS_n,\quad E,F.
$$

Their concentrations are written

$$
x=(s_0,\dots,s_n,es_0,\dots,es_{n-1},fs_1,\dots,fs_n,e,f)
\in\mathbb{R}_{>0}^{3n+3}.
$$

The $4n+2$ complexes are numbered by

$$
y_j=S_{j-1}+E,\quad y_{n+j+1}=ES_{j-1},\quad
y_{2n+j+2}=S_j+F,\quad y_{3n+j+2}=FS_j
\qquad(1\leq j\leq n),
$$

$$
y_{n+1}=S_n+E,\qquad y_{2n+2}=S_0+F.
$$

Here $y_a$ also denotes the vector of species multiplicities of complex $a$ in the stated species order. The associated system uses the [mass-action vector field](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md) with these reactions and rates.

## Depends on

- [Mass-action vector field](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Mass Action Field](../reaction-network-structure/disguised-toric-locus/toric-steady-states/mass-action-field.md)
- [State](multisite-phosphorylation/futile-cycle-steady-states/state.md)
- [Rates](multisite-phosphorylation/futile-cycle-steady-states/rates.md)

## Proof depends on

None.

## Sources

- M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi, Chemical reaction systems with toric steady states, Bull. Math. Biol. 74 (2012), 1027–1065, Section 4.1, “The n-site phosphorylation system.” <https://doi.org/10.1007/s11538-011-9685-x>
