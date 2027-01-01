# Quad-systems and entailment of contextualized conjunctive queries

**Quads.** The RDF constants form a set $\mathcal C = U \uplus B \uplus L$ of URIs $U$, blank nodes $B$ and literals $L$. A *triple* is any $(s, p, o) \in \mathcal C^3$, and a *quad* $c : (s, p, o)$ is a triple together with a URI $c$, its *context identifier*. A *quad-graph* is a set $Q$ of quads, and $\mathrm{graph}_Q(c) = \{(s, p, o) \mid c : (s, p, o) \in Q\}$ is its set of triples in context $c$.

**Bridge rules.** Fix a set $\mathcal V$ of variables, disjoint from $\mathcal C$. A *triple pattern* is an element of $(\mathcal V \cup \mathcal C)^3$, and a *quad pattern* $c : t$ is a triple pattern $t$ with a context identifier $c$. A *bridge rule* is a formula

$$
\forall \vec{x}\, \forall \vec{z}\ \bigl[c_1 : t_1(\vec{x}, \vec{z}) \wedge \dots \wedge c_n : t_n(\vec{x}, \vec{z}) \rightarrow \exists \vec{y}\ c'_1 : t'_1(\vec{x}, \vec{y}) \wedge \dots \wedge c'_m : t'_m(\vec{x}, \vec{y})\bigr]
$$

where $n \ge 1$ and $m \ge 1$ (the body and the head each have at least one quad pattern), $\vec{x}, \vec{y}, \vec{z}$ are vectors of variables, each possibly empty, with pairwise disjoint sets of entries, the body patterns $t_i$ use only variables of $\vec{x}$ and $\vec{z}$, the head patterns $t'_j$ use only variables of $\vec{x}$ and $\vec{y}$, and no pattern contains a blank node. A *quad-system* is a pair $\langle Q, R \rangle$ of a quad-graph $Q$ and a set $R$ of bridge rules; quad-systems whose rules are arbitrary bridge rules of this form are called *unrestricted*.

**Models.** A local semantics is fixed: a notion of local interpretation $I_c = \langle \Delta_c, \cdot^{c} \rangle$, with domain $\Delta_c$ and interpretation function $\cdot^{c}$, and a local satisfaction relation $\models_{\mathrm{local}}$ between local interpretations and sets of triples. A *distributed interpretation* assigns a local interpretation $I_c$ to each context identifier $c$. It is a *model* of $\langle Q, R \rangle$ when

1. $I_c \models_{\mathrm{local}} \mathrm{graph}_Q(c)$ for every context identifier $c$;
2. every constant is rigid: $a^{c} = a^{c'}$ for every constant $a$ and all context identifiers $c, c'$;
3. for every rule of $R$ as displayed above and every assignment $\sigma$ of elements of $\bigcup_c \Delta_c$ to the universally quantified variables, those of $\vec{x}$ and $\vec{z}$, such that $I_{c_i} \models_{\mathrm{local}} t_i[\sigma]$ for $i = 1, \dots, n$, there is one tuple of elements of $\bigcup_c \Delta_c$ for $\vec{y}$, shared by all head patterns, such that the extension $\sigma'$ of $\sigma$ by this tuple satisfies $I_{c'_j} \models_{\mathrm{local}} t'_j[\sigma']$ for $j = 1, \dots, m$.

For the *Simple* local semantics, this page fixes the meaning only of blank-node-free inputs: a quad-graph $Q$, a set $R$ of rules, a query and a vector of constants in none of which a blank node occurs. For such an input, the *vocabulary* $W$ is the set of URIs and literals occurring in it, and the *context index set* $K$ is the set of context identifiers occurring in $Q$, in $R$ and in the query. A distributed interpretation gives each $c \in K$ a simple interpretation $I_c$ of $W$: a nonempty set $IR_c$ of resources, a set $IP_c$ of properties, a map $IEXT_c$ from $IP_c$ to sets of pairs of elements of $IR_c$, a map $IS_c$ from the URIs of $W$ to $IR_c \cup IP_c$, a map $IL_c$ from the typed literals of $W$ to $IR_c$, and a set $LV_c \subseteq IR_c$ of literal values containing the plain literals of $W$. A plain literal denotes itself (its string, or the pair of its string and its language tag), a URI $u$ denotes $IS_c(u)$ and a typed literal $l$ denotes $IL_c(l)$; condition 2 asks $IS_c(u) = IS_{c'}(u)$ and $IL_c(l) = IL_{c'}(l)$ for all $c, c' \in K$. The variables of rules and queries range over the shared domain $\Delta = \bigcup_{c \in K} IR_c$, and an element of $\Delta$ denotes itself. A triple $(s, p, o)$ whose entries are elements of $W$ or of $\Delta$ holds in $I_c$ when the denotation of $p$ lies in $IP_c$ and the pair of the denotations of $s$ and $o$ lies in $IEXT_c$ of the denotation of $p$; so a triple whose subject or object denotes an element outside $IR_c$ fails in context $c$. A set of such triples holds in $I_c$ when each of its triples does.

**Queries.** A *contextualized conjunctive query* (CCQ) is an expression $\mathit{CQ}(\vec{x}) = \exists \vec{y}\ q_1(\vec{x}, \vec{y}) \wedge \dots \wedge q_p(\vec{x}, \vec{y})$ whose $p \ge 1$ conjuncts $q_i$ are quad patterns with free variables $\vec{x}$ and quantified variables $\vec{y}$, either vector possibly empty; it is *Boolean* when $\vec{x}$ is empty. For a vector $\vec{a}$ of constants of the length of $\vec{x}$, $\vec{a}$ is an *answer* to $\mathit{CQ}(\vec{x})$ in a distributed interpretation when some assignment $\sigma$ of elements of $\bigcup_c \Delta_c$ to the variables of $\vec{y}$ satisfies $I_{c} \models_{\mathrm{local}} t(\vec{a}, \vec{y})[\sigma]$ for each pattern $q_i = c : t$ of the query. It is a *certain answer* over a quad-system when it is an answer in every model of the quad-system; one then writes $\langle Q, R \rangle \models \mathit{CQ}(\vec{a})$.

The *CCQ entailment problem* asks, given a quad-system $\langle Q, R \rangle$ with $Q$ and $R$ finite, a CCQ $\mathit{CQ}(\vec{x})$ and a vector $\vec{a}$ of constants, whether $\vec{a}$ is a certain answer.

## Remarks

The source's claims beyond the statement above. The source asks the local semantics to come with inference rules and a closure operation that, on a finite graph, terminates in polynomial time with a finite graph of polynomial size, and names Simple, RDF, RDFS and OWL-Horst as choices that qualify (Joseph, Kuper and Serafini, arXiv:1406.0893v1, Section 2, "Semantics").

## Related topics

- [Answers of a conjunctive query](../../conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)

## Sources

- Mathew Joseph, Gabriel Kuper and Luciano Serafini, "Query Answering over Contextualized RDF/OWL Knowledge with Forall-Existential Bridge Rules: Attaining Decidability Using Acyclicity", Web Reasoning and Rule Systems (RR 2014), Lecture Notes in Computer Science 8741, pp. 60–75, 2014, <https://doi.org/10.1007/978-3-319-11113-1_5> (not read; unverified); full version arXiv:1406.0893v1, <https://arxiv.org/abs/1406.0893v1>: Section 2 ("Contextualized Quad-Systems": quads, bridge rules (1), Definition 1 and Definition 2) and Section 3 ("Query Answering on Quad-Systems": CCQs (2), certain answers, the CCQ entailment problem, and the name "unrestricted quad-systems"), in the numbering of that version.
- Patrick Hayes (ed.), *RDF Semantics*, W3C Recommendation, 10 February 2004, <https://www.w3.org/TR/2004/REC-rdf-mt-20040210/>: Section 1.3 (definition of a simple interpretation) and Section 1.4 (semantic conditions for ground graphs). The quad-systems paper cites this document for the Simple local semantics.
