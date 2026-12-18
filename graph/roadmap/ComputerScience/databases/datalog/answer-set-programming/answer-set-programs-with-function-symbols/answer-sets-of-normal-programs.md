# Answer sets of normal programs with function symbols

A normal logic program with function symbols is grounded over its Herbrand universe, possibly into infinitely many ground rules; an answer set is a model of the grounding in which every atom is derived by a rule from atoms proven earlier in some well-founded order.

**Ground programs.** A *ground rule* $r$ over a set of atoms has the form $b \leftarrow a_1, \dots, a_m, \neg a_{m+1}, \dots, \neg a_n$ or $\leftarrow a_1, \dots, a_m, \neg a_{m+1}, \dots, \neg a_n$ (a *constraint*), with $0 \le m \le n$. Write $H_r$ for the set of head atoms (at most one), $B_r^+ = \{a_1, \dots, a_m\}$ and $B_r^- = \{a_{m+1}, \dots, a_n\}$. A ground program is a set of ground rules, finite or not. An interpretation $I$ (a set of atoms, finite or not) *satisfies* $r$ if $(H_r \cup B_r^-) \cap I \ne \emptyset$ or $B_r^+ \not\subseteq I$, and is a *model* of a ground program if it satisfies all its rules. A model $I$ of a ground program $G$ is an *answer set* of $G$ if there is a function $\varphi \colon I \to \mathbb N$ such that every $a \in I$ is *proven*: some rule $r \in G$ with $H_r = \{a\}$ has $B_r^+ \subseteq I$, $B_r^- \cap I = \emptyset$ and $\varphi(b) < \varphi(a)$ for all $b \in B_r^+$.

**Programs with function symbols.** Fix a first-order language of relation symbols and function symbols with arities, the constants being the function symbols of arity $0$, and a set of variables. Terms are built from variables and constants by function symbols, and an atom $p(t_1, \dots, t_k)$ applies a relation symbol of arity $k$ to $k$ terms. A rule of the above shape over such atoms is *safe* if every variable occurring in it occurs in some positive body atom, and a *(non-ground) program* $P$ is a finite set of safe rules. The Herbrand universe $\mathrm{HU}(P)$ is the set of variable-free terms built only from the constants and function symbols occurring in $P$ (no constant is added if $P$ has none, so it may be empty). $\mathrm{Ground}(P)$ is the (possibly infinite) set of all instances of rules of $P$ obtained by replacing each variable of a rule by a term of $\mathrm{HU}(P)$; a rule without variables is its own unique instance, even when $\mathrm{HU}(P)$ is empty. An *answer set* of $P$ is an answer set of $\mathrm{Ground}(P)$.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- $P$ is *consistent* if it has an answer set ([consistency](../../is-consistent.md)), *frugal* if all its answer sets are finite ([frugality](../../is-frugal.md)), and *non-proliferous* if it has only finitely many finite answer sets ([non-proliferation](../../is-non-proliferous.md)).
- An interpretation is an answer set of a ground program exactly when it is a subset-minimal model of the Gelfond–Lifschitz reduct of the program at that interpretation, also for infinite programs and with constraints ([equivalence with stable model semantics](../../ground-is-answer-set-iff-minimal-reduct.md)).
- With function symbols, consistency is $\Sigma^1_1$-complete ([consistency of answer set programs with function symbols](asp-consistency-is-sigma11-complete.md)).

The source also states: "Deciding whether a ground program has an answer set is called consistency, which is NP-complete [Marek and Truszczyński, 1991] for normal ground programs. For non-ground normal programs without functions, this is NEXPTIME-complete [Eiter et al., 1994]" (Section 2), and "Not every frugal program is also non-proliferous. Example 4. The following ASP program admits infinitely many finite answer sets but no infinite one." (Section 4, after Definition 4).

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, "Finite Groundings for ASP with Functions: A Journey through Consistency", in *Proceedings of the Thirty-Third International Joint Conference on Artificial Intelligence (IJCAI 2024)*, 2024, pp. 3386–3394, <https://doi.org/10.24963/ijcai.2024/375>; read as arXiv:2405.15794v1, <https://arxiv.org/abs/2405.15794v1>: Section 2 (preliminaries: ground and non-ground ASP) and Definition 4 (frugal and non-proliferous programs) and Example 4 in Section 4, in the numbering of that version.
