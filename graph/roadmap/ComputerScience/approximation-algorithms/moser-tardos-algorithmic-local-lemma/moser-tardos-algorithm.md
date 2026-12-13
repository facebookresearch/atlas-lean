# Moser-Tardos resampling algorithm in the variable model

Let $(\sigma_v)_{v \in \mathcal{V}}$ be finitely many mutually independent random variables, $\sigma_v \sim \mu_v$, and let $A_1, \dots, A_m$ be events, each $A_i$ determined by the variables in a set $\mathrm{vbl}(A_i) \subseteq \mathcal{V}$. Two events are *adjacent* if they are distinct and share a variable. The *Moser-Tardos algorithm* samples every variable afresh, and while some event holds, a *selection rule* picks one event that holds, each designated variable of that event advances to its next table entry, and the other variables stay unchanged. The randomness is a *resampling table* of independent samples $T(v, k) \sim \mu_v$, the value of $v$ after its $k$-th resampling; a run is recorded by its *log* (the sequence of resampled events), and a selection rule is *valid* if it chooses an event that holds in the current assignment whenever one exists and stops exactly when none does. The fixed table entries are mutually independent; independence conditional on the choice is not asserted. The rule may be deterministic or randomized and may even inspect the whole table.

## Expansion

Statement prerequisites:

- [Lovász local lemma, general form](../../../Combinatorics/probabilistic-combinatorics/lovasz-local-lemma-general-finite.md)

## Remarks

Moser and Tardos take $\mathrm{vbl}(A)$ to be the unique minimal set of variables that determines $A$ (§1, before Algorithm 1.1) (not read; unverified); the model here allows any determining set, so a variable added to a designated set is resampled with it.

## Sources

- Robin A. Moser and Gábor Tardos, "A Constructive Proof of the General Lovász Local Lemma", Journal of the ACM 57(2), 2010. (not read; unverified)
