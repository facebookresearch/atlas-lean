# Quad-systems and entailment of contextualized conjunctive queries

**Quads.** The RDF constants form a set $\mathcal C = U \uplus B \uplus L$ of URIs $U$, blank nodes $B$ and literals $L$. A *triple* is any $(s, p, o) \in \mathcal C^3$, and a *quad* $c : (s, p, o)$ is a triple together with a URI $c$, its *context identifier*. A *quad-graph* is a set $Q$ of quads, and $\mathrm{graph}_Q(c) = \{(s, p, o) \mid c : (s, p, o) \in Q\}$ is its set of triples in context $c$.

**Bridge rules.** Fix a set $\mathcal V$ of variables, disjoint from $\mathcal C$. A *triple pattern* is an element of $(\mathcal V \cup \mathcal C)^3$, and a *quad pattern* $c : t$ is a triple pattern $t$ with a context identifier $c$. A *bridge rule* is a formula

$$
\forall \vec{x}\, \forall \vec{z}\ \bigl[c_1 : t_1(\vec{x}, \vec{z}) \wedge \dots \wedge c_n : t_n(\vec{x}, \vec{z}) \rightarrow \exists \vec{y}\ c'_1 : t'_1(\vec{x}, \vec{y}) \wedge \dots \wedge c'_m : t'_m(\vec{x}, \vec{y})\bigr]
$$

where $\vec{x}, \vec{y}, \vec{z}$ are vectors of variables with pairwise disjoint sets of entries, the body patterns $t_i$ use only variables of $\vec{x}$ and $\vec{z}$, the head patterns $t'_j$ use only variables of $\vec{x}$ and $\vec{y}$, and no pattern contains a blank node. A *quad-system* is a pair $\langle Q, R \rangle$ of a quad-graph $Q$ and a set $R$ of bridge rules; quad-systems whose rules are arbitrary bridge rules of this form are called *unrestricted*.

**Models.** A local semantics is fixed: a notion of local interpretation $I_c = \langle \Delta_c, \cdot^{c} \rangle$, with domain $\Delta_c$ and interpretation function $\cdot^{c}$, and a local satisfaction relation $\models_{\mathrm{local}}$ between local interpretations and sets of triples. A *distributed interpretation* assigns a local interpretation $I_c$ to each context identifier $c$. It is a *model* of $\langle Q, R \rangle$ when

1. $I_c \models_{\mathrm{local}} \mathrm{graph}_Q(c)$ for every context identifier $c$;
2. every constant is rigid: $a^{c} = a^{c'}$ for every constant $a$ and all context identifiers $c, c'$;
3. for every rule of $R$ as displayed above and every assignment $\sigma$ of the variables into $\bigcup_c \Delta_c$ such that $I_{c_i} \models_{\mathrm{local}} t_i[\sigma]$ for $i = 1, \dots, n$, some assignment $\sigma' \supseteq \sigma$ that also gives values to $\vec{y}$ satisfies $I_{c'_j} \models_{\mathrm{local}} t'_j[\sigma']$ for $j = 1, \dots, m$.

For the *Simple* local semantics, each local interpretation is a simple interpretation of an RDF vocabulary: a nonempty set $IR$ of resources (its domain), a set $IP$ of properties, a map $IEXT$ from $IP$ to sets of pairs of resources, a map $IS$ from URIs to $IR \cup IP$, a map $IL$ from typed literals to $IR$, and a set $LV \subseteq IR$ of literal values containing the plain literals. A triple $(s, p, o)$ whose entries are URIs, literals or domain elements holds in it when its URIs and literals belong to the vocabulary, the value of $p$ lies in $IP$, and the pair of the values of $s$ and $o$ lies in $IEXT$ of the value of $p$, where a domain element is its own value; a set of such triples holds when each of its triples holds. This fixes the models of every quad-system in which no blank node occurs.

**Queries.** A *contextualized conjunctive query* (CCQ) is an expression $\mathit{CQ}(\vec{x}) = \exists \vec{y}\ q_1(\vec{x}, \vec{y}) \wedge \dots \wedge q_p(\vec{x}, \vec{y})$ whose $q_i$ are quad patterns with free variables $\vec{x}$ and quantified variables $\vec{y}$; it is *Boolean* when $\vec{x}$ is empty. For a vector $\vec{a}$ of constants of the length of $\vec{x}$, $\vec{a}$ is an *answer* to $\mathit{CQ}(\vec{x})$ in a distributed interpretation when some assignment $\sigma$ of elements of $\bigcup_c \Delta_c$ to the variables of $\vec{y}$ satisfies $I_{c} \models_{\mathrm{local}} t(\vec{a}, \vec{y})[\sigma]$ for each pattern $q_i = c : t$ of the query. It is a *certain answer* over a quad-system when it is an answer in every model of the quad-system; one then writes $\langle Q, R \rangle \models \mathit{CQ}(\vec{a})$.

The *CCQ entailment problem* asks, given a quad-system $\langle Q, R \rangle$ with $Q$ and $R$ finite, a CCQ $\mathit{CQ}(\vec{x})$ and a vector $\vec{a}$ of constants, whether $\vec{a}$ is a certain answer.

## Remarks

The source's claims beyond the statement above. The source asks the local semantics to come with inference rules and a closure operation that, on a finite graph, terminates in polynomial time with a finite graph of polynomial size, and names Simple, RDF, RDFS and OWL-Horst as choices that qualify (Joseph, Kuper and Serafini, arXiv:1406.0893v1, Section 2, "Semantics").

## Related topics

- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)

## Sources

- Mathew Joseph, Gabriel Kuper and Luciano Serafini, "Query Answering over Contextualized RDF/OWL Knowledge with Forall-Existential Bridge Rules: Attaining Decidability Using Acyclicity", Web Reasoning and Rule Systems (RR 2014), Lecture Notes in Computer Science 8741, pp. 60–75, 2014, <https://doi.org/10.1007/978-3-319-11113-1_5>; read in the full version arXiv:1406.0893v1, <https://arxiv.org/abs/1406.0893v1>: Section 2 ("Contextualized Quad-Systems": quads, bridge rules (1), Definition 1 and Definition 2) and Section 3 ("Query Answering on Quad-Systems": CCQs (2), certain answers, the CCQ entailment problem, and the name "unrestricted quad-systems"), in the numbering of that version.
- Patrick Hayes (ed.), *RDF Semantics*, W3C Recommendation, 10 February 2004, <https://www.w3.org/TR/2004/REC-rdf-mt-20040210/>: Section 1.3 (definition of a simple interpretation) and Section 1.4 (semantic conditions for ground graphs). The quad-systems paper cites this document for the Simple local semantics.
