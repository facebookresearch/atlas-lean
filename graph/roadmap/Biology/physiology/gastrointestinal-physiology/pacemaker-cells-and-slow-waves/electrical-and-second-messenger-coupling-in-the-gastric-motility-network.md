# Electrical and second-messenger coupling in the gastric motility network

Ahmed, Venugopal and Jung specify electrical and second-messenger coupling along a chain of interstitial cells of
Cajal (ICCs), paired one-to-one with a chain of smooth-muscle (SM) cells. Let $N\ge2$ and
$J_i=\{i-1,i+1\}\cap\{1,\ldots,N\}$ for $i=1,\ldots,N$. Thus the end cells have one neighbour and the other cells
have two.

For each ICC, supply its voltage $V_i$, cytosolic calcium concentration $c_i$ and IP$_3$ concentration $p_i$;
for each SM cell, supply its voltage $U_i$. Take real voltages, nonnegative concentrations and fixed nonnegative
coefficients $G$, $G_{SM}$, $P_{Ca^{2+}}$, $P_{IP_3}$ and $g_{coup}$. These are explicit parameter domains.
The **coupling map** assigns the following currents and fluxes to these supplied state coordinates:

$$I_{g,ICC,i}=G\sum_{j\in J_i}(V_i-V_j),\qquad
J_{g,Ca^{2+},i}=-P_{Ca^{2+}}\sum_{j\in J_i}(c_i-c_j),\qquad
J_{g,IP_3,i}=-P_{IP_3}\sum_{j\in J_i}(p_i-p_j).$$

$$I_{g,SM,i}=G_{SM}\sum_{j\in J_i}(U_i-U_j),\qquad
I_{coup,i}=g_{coup}(V_i-U_i).$$

The signs and the one-to-one ICC–SM current are those of Eqs. (5)–(7), (9) and (10). This definition is the
coupling map, not an initial-value problem for the single-cell state variables.

## Remarks

The source's claims beyond the statement above. Results: "we incorporated 42 ICCs and 42 SM cells". Methods,
after Eq. (10): "the coupling current, I_coup is present only in Eq 8".

## Sources

- M. A. Ahmed, S. Venugopal, R. Jung, "Engaging biological oscillators through second messenger pathways permits emergence of a robust gastric slow-wave during peristalsis", *PLOS Computational Biology* 17(12) (2021), e1009644, published version, Methods, Eqs. (5)–(10) and the paragraph following Eq. (10); Results, subsection "A biologically realistic gastric motility network (GMN) model for the stomach", the paragraph beginning "The gastric motility network architecture consists of", and Fig 2, <https://doi.org/10.1371/journal.pcbi.1009644>.
