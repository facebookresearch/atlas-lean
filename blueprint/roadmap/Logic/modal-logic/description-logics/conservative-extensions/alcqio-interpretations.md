# ALCQIO interpretations

An ALCQIO interpretation $\mathcal I$ starts with an [ALC interpretation](../../alc-description-logic/interpretation.md): a nonempty domain $\Delta^{\mathcal I}$, an assignment $A^{\mathcal I} \subseteq \Delta^{\mathcal I}$ to each concept name, a binary relation $r^{\mathcal I}$ on $\Delta^{\mathcal I}$ for each role name, and an element $a^{\mathcal I} \in \Delta^{\mathcal I}$ for each individual name.

The value $C^{\mathcal I}$ of an [ALCQIO concept](alcqio-concepts.md) is a subset of $\Delta^{\mathcal I}$. Falsehood is empty, negation is complement in the domain, and disjunction is union. The existential restriction $\exists r.C$ holds at $d$ if $d$ has an $r$-successor in $C^{\mathcal I}$. For the additional constructors,

- $(r^-)^{\mathcal I} = \{(e,d) : (d,e) \in r^{\mathcal I}\}$;
- the nominal $\{a\}$ denotes the singleton $\{a^{\mathcal I}\}$;
- $(\leq n\;r\;C)^{\mathcal I} = \{d \in \Delta^{\mathcal I} : \#\{e \in C^{\mathcal I} : (d,e) \in r^{\mathcal I}\} \leq n\}$.

## Depends on

- [ALCQIO concepts](alcqio-concepts.md)
- [ALC interpretations](../../alc-description-logic/interpretation.md)

## Proof depends on

None.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, *Proceedings of IJCAI 2007*, pp. 453–458, [proceedings PDF](https://www.ijcai.org/Proceedings/07/Papers/071.pdf). §2, Figure 1 and the definition of an interpretation, p. 454.
