# Local types for labelled multiparty messages

A local type $T$ describes one role in a session. Let $p$ range over roles, $t$ over recursion variables and $B$ over basic value types, such as integers and booleans. The payload type $U$ of a message can itself be a local type.

$$
\begin{aligned}
U &::= B \mid T,\\
T &::= \mathbf{end} \mid t \mid \mu t.T \\
  &\quad \mid p\oplus\{\ell_i(U_i).T_i\}_{i\in I}
         \mid p\mathbin{\&}\{\ell_i(U_i).T_i\}_{i\in I}.
\end{aligned}
$$

Each choice has a nonempty index set $I$ and distinct message labels $\ell_i$ within that choice. In an internal choice $\oplus$, the role selects a label and sends the corresponding message to $p$. In an external choice $\mathbin{\&}$, it receives the message from $p$. In either case, label $\ell_i$ specifies payload type $U_i$ and continuation $T_i$.

The type $\mathbf{end}$ means termination. In $\mu t.T$, the binder $\mu t$ binds $t$ in $T$. A local type is closed if every occurrence of a recursion variable lies inside a binder for that variable, and guarded if at least one internal or external choice lies between each such occurrence and its binder. The source requires local types to be closed and guarded, as for global types; open types such as $t$ occur as subterms of closed ones.

## Sources

- N. Yoshida and P. Hou, [*Less is More Revisited: Association with Global Multiparty Session Types*](https://doi.org/10.1007/978-3-031-66673-5_14), *The Practice of Formal Methods*, Part II, LNCS 14781 (2024). In [arXiv:2402.16741v3](https://arxiv.org/abs/2402.16741v3), see §3.1, Figure 4 and the discussion of basic and local types (pp. 6–7), and Appendix A, opening paragraph and §A.1, Lemma 1 (p. 24).
