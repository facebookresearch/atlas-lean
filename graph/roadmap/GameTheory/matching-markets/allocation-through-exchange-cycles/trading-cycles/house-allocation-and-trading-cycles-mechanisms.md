# House allocation and trading-cycles mechanisms

Let $I$ be a finite set of agents with decidable equality, possibly empty, and $H$ a set of houses. If $I$ is empty and $H$ is not, no control-rights structure exists. Each agent $i$ has a strict preference $\succ_i$ over $H$ (a [strict total order](../../../../Order/ordered-sets/strict-total-orders/strict-total-order.md)); a preference profile $\succ$ gives one to every agent. A *submatching* is a one-to-one map $\sigma : J \to H$ from some $J \subseteq I$; $I_\sigma = J$ and $H_\sigma$ are its matched agents and houses, and $\bar I_\sigma = I \setminus I_\sigma$, $\bar H_\sigma = H \setminus H_\sigma$ the unmatched ones. Submatchings are ordered by inclusion of their graphs. A *matching* is a submatching with $I_\sigma = I$. A *mechanism* $\varphi$ maps each preference profile $\succ$ to a one-to-one map $\varphi(\succ) : I \to H$; write $\varphi_i(\succ)$ for the house of agent $i$.

A structure of control rights assigns a controller $c_\sigma(h)\in I$ and a type $b_\sigma(h)\in\{\text{ownership},\text{brokerage}\}$ for each house $h$ at every map $\sigma:I\to H\cup\{\text{unassigned}\}$, including maps not defining submatchings. At a submatching that is not a matching, each unmatched house must have an unmatched controller. The agent $c_\sigma(h)$ *controls* an unmatched house $h$ at $\sigma$; it *owns* $h$ if the type is ownership and *brokers* $h$ otherwise. It is *consistent* if it satisfies the following. At submatchings that are not matchings:

- (R1) At each $\sigma$ at most one house is brokered.
- (R2) If $i$ is the only agent of $\bar I_\sigma$, then $i$ owns every house of $\bar H_\sigma$.
- (R3) An agent who brokers a house at $\sigma$ controls no other house at $\sigma$.
- For submatchings $\sigma \subsetneq \sigma'$, $\sigma'$ not a matching, and an agent $i \in \bar I_{\sigma'}$ who owns a house $h \in \bar H_{\sigma'}$ at $\sigma$, requirements R4–R6 hold.
    - (R4) $i$ owns $h$ at $\sigma'$.
    - (R5) If $i' \in \bar I_{\sigma'}$ brokers $h' \in \bar H_{\sigma'}$ at $\sigma$, then $i'$ brokers $h'$ at $\sigma'$ or $i$ owns $h'$ at $\sigma'$.
    - (R6) If an agent $i' \ne i$ of $\bar I_{\sigma'}$ controls $h' \in \bar H_{\sigma'}$ at $\sigma$, then $i'$ owns $h$ at $\sigma \cup \{(i, h')\}$.

The *trading-cycles algorithm* starts from the empty submatching $\sigma_0$. In round $r$, every house of $\bar H_{\sigma_{r-1}}$ points to the agent who controls it at $\sigma_{r-1}$; an agent who brokers a house points to his most preferred house among the houses owned at $\sigma_{r-1}$, and every other agent of $\bar I_{\sigma_{r-1}}$ points to his most preferred house of $\bar H_{\sigma_{r-1}}$, an agent with no most-preferred eligible house pointing to none. Every agent of $\bar I_{\sigma_{r-1}}$ on a cycle of this pointing receives the house he points to, which gives $\sigma_r$. An agent pointing to none stays unmatched. A mechanism $\varphi$ is a *trading-cycles mechanism* if, for some consistent structure of control rights, the algorithm run on each profile $\succ$ for $|I|$ rounds matches each agent $i$ to $\varphi_i(\succ)$.

## Sources

- Marek Pycia and M. Utku Ünver, "Incentive compatible allocation and exchange of discrete resources", Theoretical Economics 12 (2017), 287–329, Section 2 and Definitions 2–3 with requirements R1–R6 and the algorithm (Section 3.3, pp. 296–298), under the source's simplifying assumption |H| > |I|. <https://doi.org/10.3982/TE2201> The source states R6 without the condition $i' \ne i$, which its account of R6 implies ("when an agent $i$ is matched with a house controlled by $i'$").
