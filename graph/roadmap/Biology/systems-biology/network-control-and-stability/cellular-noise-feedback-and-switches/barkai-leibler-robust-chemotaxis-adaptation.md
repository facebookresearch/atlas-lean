# Barkai–Leibler robust exact adaptation theorem for bacterial chemotaxis

This node covers the robust exact adaptation theorem of N. Barkai and S. Leibler (1997) and T.-M. Yi, Y. Huang, M. I. Simon, and J. Doyle (2000) for the *Escherichia coli* chemotaxis receptor-methylation network. Consider a receptor complex distributed across methylation states $m \in \{0, 1, \dots, M\}$ with ligand-dependent active fraction $a_m(L)$, methylated by CheR at rate $k_R R$ acting exclusively on *inactive* receptors (or at zero-order saturation) and demethylated by CheB at rate $k_B B$ acting exclusively on *active* receptors. Letting $A(t) = \sum_m a_m(L) x_m(t)$ be total receptor activity and $M_{\text{tot}}(t) = \sum_m m x_m(t)$ total methylation, the Barkai–Leibler structural condition forces the methylation balance ODE to depend only on $A(t)$ (modulo boundary states $m = 0, M$):

$$
\frac{d M_{\text{tot}}}{dt} = k_R R\, (X_{\text{tot}} - A) - k_B B\, A \quad \text{(or } k_R R - k_B B\, A\text{)},
$$

which implements exact integral feedback control: the unique steady-state activity $A^* = k_R R / (k_B B)$ is identically independent of the external ligand concentration $L$ and remains exact under arbitrary perturbations of all kinetic parameters (robustness), contrasting with fine-tuned non-robust adaptation.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the Barkai–Leibler methylation-state ODE system on $m \in \{0, \dots, M\}$ and identification of the structural assumptions (activity-dependent demethylation, zero-order methylation, boundary neglect).
2. Proof of exact integral feedback: $\frac{d}{dt} \sum_m m x_m = f(A)$ independent of $L$, implying $A^*$ is invariant under step changes in $L$ and arbitrary parameter perturbations.
3. Necessary-and-sufficient internal-model control characterization (Yi–Huang–Simon–Doyle, 2000) showing integral feedback is required for structural robust exact adaptation.

## Sources

- N. Barkai and S. Leibler, "Robustness in simple biochemical networks", *Nature* 387 (1997), 913–917.
- T.-M. Yi, Y. Huang, M. I. Simon, and J. Doyle, "Robust perfect adaptation in bacterial chemotaxis through integral feedback control", *Proceedings of the National Academy of Sciences* 97 (2000), 4649–4653.
