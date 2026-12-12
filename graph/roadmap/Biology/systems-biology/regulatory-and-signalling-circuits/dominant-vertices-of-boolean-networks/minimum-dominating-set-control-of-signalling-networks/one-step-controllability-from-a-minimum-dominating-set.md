# One-step controllability of a nonlinear network from a minimum dominating set

Let $G = (V, E)$ be a directed network on nodes $x_1, \dots, x_n$ (for example proteins of a signalling network). A set $U \subseteq V$ is a **dominating set** if every node not in $U$ has an in-neighbour in $U$; a **minimum dominating set** (MDS) is one of least size. Consider discrete-time dynamics

$$x_i(t+1) = f_i\big(x_{i_1}(t), \dots, x_{i_k}(t)\big),$$

where $x_{i_1}, \dots, x_{i_k}$ are the in-neighbours of $x_i$, and fix a target domain $D \subseteq \mathbb{R}$. Assume:

- **Condition (#2):** each $f_i$ can be steered by any single argument: for every $j$, every choice of the other $k - 1$ arguments in $\mathbb{R}$ and every $b \in D$, there is $a_j \in \mathbb{R}$ with $f_i(a_1, \dots, a_k) = b$;
- **Condition (#1):** every node of an MDS $U$ receives its own control signal $u_i(t)$, which overrides its state, and every edge $(x_j, x_i)$ leaving $U$ carries its own control signal $u_{j,i}(t)$, which replaces the value $x_j(t)$ seen by $x_i$.

Write the controlled system as $x(t+1) = F(x(t), u(t))$.

**Proposition (Proposition 1 of the source, in its Results, "Control models on minimum dominating set").** Under Conditions (#1) and (#2), for every $a \in \mathbb{R}^n$ and every $b \in D^n$ there is a control vector $u$ with $b = F(a, u)$: the network can be driven from any state to any state in $D^n$ in one step.

## Expansion

For $x_i \in U$ set $u_i = b_i$. For $x_i \notin U$, domination gives at least one in-neighbour $x_{i_1} \in U$; set the signals on the other edges from $U$ into $x_i$ to $0$, keep the remaining inputs at their current values, and choose $u_{i_1, i}$ by Condition (#2) so that $f_i = b_i$. The source's examples of Condition (#2) (Results, "Control models on minimum dominating set"): every linear $f_i$ depending on all its inputs, with $D = \mathbb{R}$; and $f_i(x_{i_1}, \dots, x_{i_k}) = \alpha_i x_{i_1} x_{i_2} \cdots x_{i_k} - \beta_i x_i$ and $f_i(x_{i_1}, \dots, x_{i_k}) = 1/\big(1 + \exp(a_{i_1}x_{i_1} + \cdots + a_{i_k}x_{i_k})\big)$, with $D = \mathbb{R} \setminus \{0\}$ and $D = \{x \mid 0 < x < 1\}$ respectively, where $\alpha_i$, $\beta_i$ and the $a_{i_j}$ are nonzero constants and the first also requires $x_{i_j} \ne 0$ for every $j$; the first fails Condition (#2), see the last paragraph. For linear dynamics, the source cites that Condition (#1) with the MDS as driver set gives structural controllability (Nacher and Akutsu 2012). In contrast with maximum-matching driver sets, whose critical nodes are exactly the nodes of in-degree zero, the MDS model in the source identifies far fewer driver nodes in human signalling networks infected by HIV-1 or HCV, and viral proteins preferentially target MDS-critical nodes. The source also compares two classifications of nodes, one by their presence in minimum dominating sets (critical if a node belongs to every MDS, intermittent if to some, redundant if to none) and one by the effect of deleting the node on the size of an MDS (indispensable, dispensable or neutral), and proves that "in an MDS, every indispensable node is critical and every redundant node is neutral" (Methods, "Classification of nodes based on their impact to size of driver nodes set in MDS", Propositions 1 and 2), noting there: "We mainly considered undirected networks. However, the proofs can be applied to directed networks too."

Derived here, not stated in the source: the source's product example does not satisfy Condition (#2) on its domain. Its term $-\beta_i x_i$ involves the current state $x_i$, which is not one of the arguments $x_{i_1}, \dots, x_{i_k}$ unless $x_i$ is its own in-neighbour. With the other arguments nonzero, $\alpha_i a_1 \cdots a_k - \beta_i x_i = b$ forces $a_j = (b + \beta_i x_i)/\big(\alpha_i \prod_{l \ne j} a_l\big)$, which is $0$, excluded by $x_{i_j} \ne 0$, when $b = -\beta_i x_i$; for example $k = 1$, $\alpha_i = \beta_i = 1$, $x_i = 1$ and $b = -1 \in D$. Without the term $-\beta_i x_i$, the product $\alpha_i x_{i_1} \cdots x_{i_k}$ satisfies Condition (#2) for $D = \mathbb{R} \setminus \{0\}$ on nonzero arguments, with $a_j = b/\big(\alpha_i \prod_{l \ne j} a_l\big) \ne 0$.

## Sources

- V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha, G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular signalling reveals viruses are actively controlling molecular systems*, Scientific Reports 9 (2019), 2066. DOI: <https://doi.org/10.1038/s41598-018-38224-9>. PMCID: PMC6375943.
- J. C. Nacher and T. Akutsu, *Dominating scale-free networks with variable scaling exponent: heterogeneous networks are not difficult to control*, New Journal of Physics 14 (2012), 073005.
