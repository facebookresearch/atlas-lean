# Type sets consistent with past play

For a protocol $(G, S_N)$ with [discrete types](ascending-auction-protocols-with-discrete-types.md) and a history $h$, let $\Theta^h_i$ be the set of types $\theta_i$ whose strategy $S_i(\cdot, \theta_i)$ takes, at every information set of $i$ met on the way to $h$, the action that leads towards $h$; let $\Theta^h_{\hat N} = \prod_{i \in \hat N}\Theta^h_i$, and let $\underline\theta^h_i$ and $\bar\theta^h_i$ be the least and greatest elements of $\Theta^h_i$. These sets are unchanged at moves of other players, shrink along histories ($h \preceq h'$ implies $\Theta^h_i \supseteq \Theta^{h'}_i$), and, by perfect recall, agree at histories in the same information set of $i$, so $\Theta^{I_i}_i$ is well defined. Let

$$W^h_i = \{\theta_i \in \Theta^h_i : \tilde y(\theta_i, \theta_{-i}) = i \text{ for some } \theta_{-i} \in \Theta^h_{-i}\}, \qquad L^h_i = \{\theta_i \in \Theta^h_i : \tilde y(\theta_i, \theta_{-i}) \neq i \text{ for some } \theta_{-i} \in \Theta^h_{-i}\}$$

be the types of $i$ that may reach $h$ and then win, respectively lose. The protocol is *winner-pooling* if at every information set $I_i$ and $h \in I_i$, either all types in $W^h_i$ take the same action at $I_i$, or $W^h_i \cap L^h_i = \varnothing$.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5.2, the sets (7)–(9) and Proposition 9, the sets (11)–(12) and Definition 22 (pp. 456–457).
