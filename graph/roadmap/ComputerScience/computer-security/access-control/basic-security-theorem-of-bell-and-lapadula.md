# Basic security theorem of Bell and LaPadula

In the Bell–LaPadula model a *state* (see [Bell–LaPadula state](state.md)) records a current access set $b$ of triples (subject, object, access attribute), an access permission matrix $M$ (so that $M(s,o)$ is the set of attributes permitted for the subject $s$ and the object $o$), and level functions giving each subject a clearance (its maximum level) and a current level and each object a classification, with the levels partially ordered by dominance. Fix the set of attributes that involve observation, the set of attributes that involve alteration (an attribute can be in both) and a set of *trusted* subjects. A state satisfies:

- the *ss-property* (simple security) if for every current access $(s, o, a)$ whose attribute $a$ involves observation, the clearance of the subject $s$ dominates the classification of the object $o$;
- the *pairwise $*$-property* if for every subject $s$ that is not trusted, whenever $s$ has a current access with an observing attribute to an object $o_1$ and a current access with an altering attribute to an object $o_2$, the classification of $o_2$ dominates that of $o_1$;
- the *ds-property* (discretionary security) if every current access $(s, o, a)$ is permitted by the matrix: $a \in M(s,o)$.

A state is *secure* if it has all three properties, that is, if every current access passes the test of [Validity of an access relative to a state](access-ok.md) (see [Secure state](secure.md)). A *system* is given by a labelled transition system $W$, each of whose steps is labelled by a request and a decision and leads from a state to a state; a state is *reachable* if it is reached from the initial state $z_0$ by a finite sequence of steps of $W$, possibly the empty one.

**Theorem (basic security theorem).** Every state reachable from $z_0$ in $W$ is secure if and only if $z_0$ is secure and, for every step $z \to z'$ of $W$ whose source $z$ is reachable from $z_0$, with current access sets $b$ and $b'$:

1. every triple of $b' \setminus b$ is valid relative to the resulting state $z'$, that is, satisfies the ss-, $*$- and ds-conditions there, with the resulting clearances, classifications, matrix and current accesses (the $*$-condition being imposed on the subjects that are not trusted); and
2. every triple of $b$ that is not valid relative to $z'$ is not in $b'$.

In particular, if every step preserves security and $z_0$ is secure, every reachable state is secure.

This is a finite-trace variant with the pairwise $*$-property. The source's basic security theorem (Corollary A1, with Theorems A1 to A3) states the $*$-property and its preservation conditions with the subjects' current levels (Theorem A2), and its actions are the steps of the appearances of the system, which are infinite sequences of states.

## Remarks

The source's claims beyond the statement above. On the source's version of the theorem: "Corollary A1: $\Sigma(R, D, W, z_0)$ is a secure system iff $z_0$ is a secure state and $W$ satisfies the conditions of theorems A1, A2, and A3 for each action." (Appendix, p. 94.) On the form of the $*$-property used by the theorem: "Thus the definition of *-property is now refined in terms of current-level (subject)" (Section II, after the pairwise definition of the $*$-property). On systems: "It has been shown that the entire system specified by a set of rules satisfies all three security properties--the ss-property, the *-property, and the ds-property--provided each rule itself introduces no exception to these properties." (Section II, p. 11.)

## Sources

- D. E. Bell and L. J. LaPadula, *Secure Computer Systems: Unified Exposition and Multics Interpretation*, MITRE Technical Report MTR-2997, 1976, <https://csrc.nist.gov/files/pubs/conference/1998/10/08/proceedings-of-the-21st-nissc-1998/final/docs/early-cs-papers/bell76.pdf>: Section on security properties (ss-property, $*$-property, ds-property), the summary of the basic security theorem, and the Appendix (Theorems A1–A4, Corollaries A1 and A2).
