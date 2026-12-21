# Global types for labelled multiparty messages

A global type $G$ describes a session from the perspective of all its roles. Write $p,q$ for roles, $t$ for a recursion variable and $U_i$ for a payload type, either a basic value type or a local session type. The grammar is

$$
G ::= \mathbf{end} \mid t \mid \mu t.G
    \mid p \to q : \{\ell_i(U_i).G_i\}_{i\in I}.
$$

In a transmission, $p$ and $q$ must be distinct, the index set $I$ must be nonempty and the labels $\ell_i$ must be pairwise distinct within the transmission. The sender $p$ chooses $i\in I$ and sends $q$ a message with label $\ell_i$ and payload of type $U_i$. The session then follows the global type $G_i$.

The type $\mathbf{end}$ means termination. The expression $\mu t.G$ binds the global recursion variable $t$ in $G$. For global recursion, closedness requires a binder for each global variable occurrence. Guardedness requires a transmission between each global binder and every occurrence it binds. A local type carried as a payload $U_i$ is subject to the local rules for closedness and guardedness: an internal or external choice guards local recursion, not the enclosing transmission. The source requires closed, guarded types but allows open subterms such as $t$.

## Depends on

- [Local types for labelled multiparty messages](local-types-for-labelled-messages.md)

## Sources

- N. Yoshida and P. Hou, [*Less is More Revisited: Association with Global Multiparty Session Types*](https://doi.org/10.1007/978-3-031-66673-5_14), *The Practice of Formal Methods*, Part II, LNCS 14781 (2024). In [arXiv:2402.16741v3](https://arxiv.org/abs/2402.16741v3), see §3.1, Figure 4 and the transmission and recursion clauses (p. 6), and Appendix A, opening paragraph and §A.1, Lemma 1 (p. 24).
