# Second-messenger coupled ICC chain of the gastric motility network

Ahmed, Venugopal and Jung model the gastric pacemaker network as a longitudinal chain of $N$ interstitial cells of
Cajal (ICC), $i = 1, \dots, N$ with $N\ge2$ (an explicit page restriction), each paired one-to-one with a smooth muscle (SM) cell, with nearest-neighbour coupling
along both chains: the neighbours of cell $i$ are the cells $j \in \{i - 1, i + 1\} \cap \{1, \dots, N\}$, so the two end cells
have one neighbour each. Neighbouring ICCs exchange current through gap junctions and also exchange the second messengers
Ca$^{2+}$ and IP$_3$ by linear diffusive fluxes,

$$I_{g,ICC,i} = G\sum_j (V_i - V_j), \qquad J_{g,Ca^{2+},i} = -P_{Ca^{2+}}\sum_j\big([Ca^{2+}]_i - [Ca^{2+}]_j\big), \qquad J_{g,IP_3,i} = -P_{IP_3}\sum_j\big([IP_3]_i - [IP_3]_j\big),$$

with the sums over the neighbours $j$ of $i$, a gap-junction conductance $G$ and permeabilities $P_{Ca^{2+}}$ and $P_{IP_3}$. The
coupling enters the ICC equations as follows. As explicit domains for the displayed terms, take
$C_{m,ICC},C_{m,SM},F,V_{cyto},k_v,k_4>0$ and all other displayed coefficients finite; the ionic-current and flux
functions named below are supplied by the adopted single-cell models.

$$C_{m,ICC}\frac{dV_{ICC}}{dt} = -\Big(\sum I_{ion,ICC} + I_{g,ICC}\Big), \qquad \frac{d[Ca^{2+}]_i}{dt} = f_c\left(\frac{-I_{L\text{-type}} - I_{VDDR}}{F\,V_{cyto}} + J_{leak} - J_{PMCA} + J_{g,Ca^{2+}}\right),$$

$$\frac{d[IP_3]}{dt} = P_{MV}\left(1 - \frac{V_m^8}{k_v^8 + V_m^8}\right) - \eta[IP_3] - V_{m4}\frac{[IP_3]^4}{k_4^4 + [IP_3]^4} + \beta + J_{g,IP_3},$$

where $V_m$ is the ICC membrane potential and $[Ca^{2+}]_i$, $[IP_3]$ are the cytosolic Ca$^{2+}$ and IP$_3$ concentrations of
ICC $i$ (in the source's single-cell equation the subscript of $[Ca^{2+}]_i$ means intracellular, while in the coupling
fluxes it indexes the cell), $\beta$ is an enteric neural drive to IP$_3$ production that decreases along the
chain, and the ionic currents and the remaining fluxes come from the adopted ICC cell model. Each SM cell couples
electrically to its neighbouring SM cells and receives current from its own ICC,

$$C_{m,SM}\frac{dV_{SM}}{dt} = -\Big(\sum I_{ion,SM} + I_{g,SM} - I_{coup}\Big), \qquad I_{coup} = g_{coup}(V_{ICC} - V_{SM}), \qquad I_{g,SM,i} = G_{SM}\sum_j(V_{i,SM} - V_{j,SM}).$$

As printed, the ICC voltage equation contains no $I_{coup}$ term, so the ICC–SM coupling acts on the SM cells only.
This page specifies the coupling terms and the equations into which they enter, not a complete definition of the
adopted single-cell current and flux functions.

## Depends on

## Proof depends on

## Sources

- M. A. Ahmed, S. Venugopal, R. Jung, "Engaging biological oscillators through second messenger pathways permits emergence of a robust gastric slow-wave during peristalsis", *PLOS Computational Biology* 17(12) (2021), e1009644, Methods, Eqs. (1)–(10), and Results ("Gastric motility network architecture": the nearest-neighbour chain and its boundary cells), <https://doi.org/10.1371/journal.pcbi.1009644>; equations read from the JATS MathML of the PubMed Central copy.
