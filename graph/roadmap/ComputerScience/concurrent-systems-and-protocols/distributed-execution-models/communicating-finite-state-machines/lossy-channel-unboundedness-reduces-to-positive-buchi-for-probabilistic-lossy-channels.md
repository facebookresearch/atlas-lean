# A lossy channel system is unbounded exactly when a scheduler of its success gadget visits success infinitely often

Let $\mathcal L = (Q, \{c\}, M, \Delta)$ be a [lossy channel system](lossy-channel-systems.md) with one channel and initial configuration $(q, \varepsilon)$, and let $\tau \in (0, 1)$. A *cleaning gadget* for $M$ is a lossy channel system on one channel over $M \cup \{\$\}$, with $\$ \notin M$, and with an entry location in and an exit location out, such that for every $w \in M^*$ no configuration $(\mathit{out}, v)$ with $v \ne \varepsilon$ is reachable from $(\mathit{in}, w)$, and some scheduler that depends only on the current configuration reaches $(\mathit{out}, \varepsilon)$ from $(\mathit{in}, w)$ with probability $1$. Let $\mathcal L'$ extend $\mathcal L$ with a cleaning gadget whose location in is a new location retry and whose location out is identified with $q$, and with new locations success and sink, with rules from every location of $Q$ to retry and to success, a rule from success to retry that receives a message, a rule from success to sink, and no rule leaving sink. Consider $(\mathcal L', \tau)$ as a Markov decision process on configurations (location and channel contents): a scheduler chooses, from the history, an enabled rule, which is fired perfectly, and then each message in the channel is lost independently with probability $\tau$. Then $\mathcal L$ has infinitely many configurations reachable from $(q, \varepsilon)$ if and only if some scheduler $\mathcal U$ of $(\mathcal L', \tau)$ has $\Pr_{\mathcal U}((q, \varepsilon) \models \Box \Diamond \mathit{success}) > 0$.

## Depends on

- [Lossy channel systems](lossy-channel-systems.md)

## Proof depends on

None.

## Expansion

- Prove that for every finite message set $M$ a cleaning gadget for $M$ exists (Baier, Bertrand and Schnoebelen, Section 5.1, Figure 3 and Lemma 5.2).
- Prove that $\mathcal L'$ is computable from $\mathcal L$ (Baier, Bertrand and Schnoebelen, Section 5.3.1).
- Prove that from a configuration whose channel holds $k$ messages, all of them are lost in one step with probability $\tau^k$ (Baier, Bertrand and Schnoebelen, proof of Proposition 5.8).
- Prove that if, at infinitely many stopping times of a run of a Markov decision process under a fixed scheduler, the next step enters a set of configurations with probability at least $p > 0$, then the run enters that set almost surely (used without proof in Baier, Bertrand and Schnoebelen, proof of Proposition 5.8).
- Prove that a scheduler of $\mathcal L'$ that aims at a configuration reachable in $\mathcal L$ from $(q, \varepsilon)$, and moves to retry and back to $(q, \varepsilon)$ through the cleaning gadget after each loss that leaves its planned path, reaches that configuration almost surely (Baier, Bertrand and Schnoebelen, proof of Proposition 5.9).
- Prove that $\prod_{n \ge 1} (1 - \tau^n) > 0$ for every $\tau \in (0, 1)$ (not covered in Baier, Bertrand and Schnoebelen).

## Sources

- C. Baier, N. Bertrand and Ph. Schnoebelen, "Verifying nondeterministic probabilistic channel systems against ω-regular linear-time properties", *ACM Transactions on Computational Logic*; read as arXiv:cs/0511023v3, <https://arxiv.org/abs/cs/0511023v3>: Section 5.1 (Figure 3, Lemma 5.2), Section 5.3.1 (Figure 6, Propositions 5.8 and 5.9, Corollary 5.11).
