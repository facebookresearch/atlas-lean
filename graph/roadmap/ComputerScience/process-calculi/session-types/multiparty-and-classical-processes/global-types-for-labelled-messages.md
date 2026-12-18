# Global types for labelled multiparty messages

A global type $G$ describes a session from the perspective of all its roles. Write $p,q$ for roles, $t$ for a recursion variable and $U_i$ for a payload type, either a basic value type or a local session type. The grammar is

$$
G ::= \mathbf{end} \mid t \mid \mu t.G
    \mid p \to q : \{\ell_i(U_i).G_i\}_{i\in I}.
$$

In a transmission, $p$ and $q$ must be distinct, the index set $I$ must be nonempty and the labels $\ell_i$ must be pairwise distinct within the transmission. The sender $p$ chooses $i\in I$ and sends $q$ a message with label $\ell_i$ and payload of type $U_i$. The session then follows the global type $G_i$.

The type $\mathbf{end}$ means termination. The expression $\mu t.G$ binds $t$ in $G$. A global type is closed if every occurrence of a recursion variable lies inside a binder for that variable, and guarded if at least one transmission lies between each such occurrence and its binder. The source requires global types to be closed and guarded (its contractiveness requirement); open types such as $t$ occur as subterms of closed ones.

## Depends on

- [Local types for labelled multiparty messages](local-types-for-labelled-messages.md)

## Sources

- N. Yoshida and P. Hou, [*Less is More Revisited: Association with Global Multiparty Session Types*](https://mrg.cs.ox.ac.uk/publications/less_is_more_revisited_association_with_global_multiparty_session_types/main.pdf), *The Practice of Formal Methods*, Part II, LNCS 14781 (2024), §3.1, Figure 4 and the discussion of basic and global types (p. 6 of the authors' copy).
