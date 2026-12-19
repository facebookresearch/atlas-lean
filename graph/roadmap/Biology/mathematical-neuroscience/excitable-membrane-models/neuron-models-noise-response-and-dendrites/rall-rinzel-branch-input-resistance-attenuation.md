# Rall-Rinzel branch input resistance and steady attenuation

For a neuron with at least two identical dendritic trees obeying Rall's 3/2-power rule, steady current injected at one terminal tip meets a higher input resistance than at the soma, and attenuates more on its way to the soma than from the soma into the other trees.

Let a neuron consist of a soma, a point junction with lumped somatic conductance $G_S \ge 0$ and current conservation, and $N \ge 2$ identical dendritic trees, each with symmetric branching of orders $0, \dots, M$, $M \ge 0$, satisfying $d_k^{3/2} = 2 d_{k+1}^{3/2}$ at every branch point, sealed terminal tips and the same electrotonic length $L > 0$ from the soma to every tip. A steady current $I > 0$ is injected at one tip of the first tree, and $V$ solves $V'' = V$ (electrotonic units) on each segment with continuity and current conservation at branch points. Let $R_N$ be the input resistance at the soma, $R_B$ that at the injection tip, and $V_B$, $V_S$, $V_T$ the steady voltages at the injection tip, the soma and a tip of another tree.

**Theorem (Rall and Rinzel, 1973).** Under the hypotheses above, superposing the equivalent-cylinder solution with antisymmetric components gives $R_B$ and the attenuation factors in closed form, and

$$
R_B > R_N, \qquad \frac{V_B}{V_S} > \frac{V_S}{V_T} = \cosh L > 1 .
$$

The trees not receiving the input are electrotonically compact relative to the injected path: their tips are only attenuated by $\cosh L$, while the injected branch carries a steep gradient toward the soma.

## Depends on

None.

## Proof depends on

- [Rall's equivalent-cylinder theorem for passive dendritic trees](../../hodgkin-huxley-model/cable-theory-of-dendrites/ralls-equivalent-cylinder-theorem-for-passive-dendritic-trees.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Steady cable equation on symmetric trees obeying the 3/2-power rule with a lumped soma.
2. Superposition of the equivalent-cylinder component and antisymmetric components vanishing at lower-order branch points.
3. Closed forms for R_B and the attenuation factors and the strict comparisons for N >= 2.

## Sources

- [W. Rall and J. Rinzel, *Branch input resistance and steady attenuation for input to one branch of a dendritic neuron model*, Biophys. J. 13 (1973), 648-688](<https://doi.org/10.1016/S0006-3495(73)86014-X>)
