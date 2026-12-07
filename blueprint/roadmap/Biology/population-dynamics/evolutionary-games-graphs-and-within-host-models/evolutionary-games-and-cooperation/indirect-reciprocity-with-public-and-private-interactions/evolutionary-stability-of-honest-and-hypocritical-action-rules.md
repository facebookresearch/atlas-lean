# Evolutionary stability of honest and hypocritical action rules

**Model.** In an infinitely large population, random pairs are formed of a donor and a recipient. The donor either cooperates (cost $c>0$ to the donor, benefit $b > c$ to the recipient) or defects (no cost, no benefit). Each interaction is public with probability $p$ and private with probability $1-p$; a public interaction is always observed, a private one with probability $q$, where $0<p<1$ and $0<q<1$, so an interaction is observed with probability

$$\bar q = p + (1-p)\,q .$$

Every player carries a binary reputation (good or bad) on which everyone agrees. An **action rule** is a four-letter word over $\{C, D\}$ giving the donor's move against a good recipient in public, a bad recipient in public, a good recipient in private, and a bad recipient in private; there are $16$ rules. When an interaction is observed, the donor's new reputation is the one assigned by a common **second-order social norm**, a map from (action, recipient's reputation, public or private) to {good, bad}, except that with probability $e_1$ in a public and $e_2$ in a private interaction the opposite reputation is assigned; otherwise the donor's reputation is unchanged; there are $256$ norms. After each interaction a player stays in the population with probability $\omega$, and a leaver is replaced by a newcomer with the same action rule, whose reputation is good with probability equal to the current fraction of good players. Reputations equilibrate on a faster time scale than selection acts on action rules, and a rule is an **evolutionarily stable strategy (ESS)** under a norm when, in a population playing it, it is the unique best response among the $16$ rules, payoffs being taken at the equilibrium of reputations. The results are those of the source's reduced model, with negligibly small but positive error rates, $e_1,e_2\to0$, and $\omega\to1$ (S1 Text, Sections 1.1, 2.3 and 4.1, Table G). In a given situation, the norm assesses by **Simple Standing**, **Stern Judging** or **Shunning** when it calls cooperation with a good recipient good and defection against a good recipient bad, and against a bad recipient calls both cooperation and defection good (Simple Standing), defection good and cooperation bad (Stern Judging), or both bad (Shunning).

**Theorem.** Across all $256$ norms:

- unconditional defection $DDDD$ is an evolutionarily stable strategy (ESS) under every norm;
- if $b/c < \bar q/q$ and $b/c < \bar q/p$, then $DDDD$ is the only ESS;
- if $b/c > \bar q/p$, the hypocritical rule $CDDD$ (cooperate with good recipients only in public) is an ESS under suitable norms;
- the honest rule $CDCD$ (cooperate with good recipients, defect against bad ones, in both settings) is an ESS under a norm exactly when $b/c > \bar q/q$ and the norm assesses each of the two situations by Simple Standing, Stern Judging or Shunning, possibly a different one in each; these are $9$ norms;
- if $b/c > \bar q/[(1-p)q]$, the rule $CCCD$ is an ESS under suitable norms, and if $b/c > \bar q/(pq)$, the rule $CDCC$ is an ESS under suitable norms.

Moreover $\bar q/q = 1 + p(1-q)/q < 1/q$.

## Remarks

The source's main text describes the model without assessment errors and notes that it "can further be extended by incorporating the effect of errors and finite time horizon" (Models); its results are those of the reduced model of S1 Text, Section 4.1, with negligibly small but positive error rates and $\omega\to1$, which the main text leaves implicit. With no errors the clause on $CDCD$ fails, see the Expansion.

The source studies $0<p,q<1$ (S1 Text, Section 4.1), with $c>0$ and $b>0$ (S1 Text, Section 1.1 and Table A), and does not consider the case of several best responses (S1 Text, Section 2.3). It finds the norms of the clause on $CDCD$ by an exhaustive search: there are $9$ of them (Fig. 2; S1 Text, Section 3.4, types $5\gamma$ to $8\gamma$).

The source compares the condition $b/c>\bar q/q$ with the condition $b/c>1/q$ of a previous model, in which observers are always present but donors remember the recipient's reputation only with probability $q$, and notes that $b/c>\bar q/q$ requires a lower benefit-to-cost ratio (Introduction; Results).

## Proof sketch

Stability is checked by dynamic programming: in a resident population playing a given rule, compute the value $v$ of holding a good rather than a bad reputation, then check that every letter of the rule is a best response given $v$. For the honest rule the dangerous mutant is the hypocrite. Consider a good donor meeting a good recipient in private. Cooperating costs $c$ and preserves the good reputation. Defecting saves $c$ but, with probability $q$, earns a bad reputation; a bad player receives no help (losing $b$ per interaction as recipient) until an observed good act restores the reputation, which takes on average $1/\bar q$ interactions. Defection therefore costs $qb/\bar q$ in expectation, and cooperation is the better reply exactly when $c < qb/\bar q$, that is $b/c > \bar q/q$. The other thresholds arise in the same way from the corresponding most dangerous deviations. Under the Scoring norm (cooperation good, defection bad) the honest rule is not an ESS (apart from the degenerate case $v = c$), because cooperation and defection then cannot both be best responses against good and bad recipients. Multiple ESS can coexist; when $1 < b/c < 2$ there is a region of $(p,q)$ in which no rule other than $DDDD$ is stable.

## Expansion

Derived here, not stated in the source. With no errors, $e_1=e_2=0$, the clause on $CDCD$ fails: with $b=5$, $c=1$, $p=q=1/2$ and Stern Judging in both situations, honest residents are all good at the equilibrium of reputations, and the rule $CDCC$, which differs from $CDCD$ only against bad recipients in private, earns exactly as much as $CDCD$ both among $CDCD$ residents and among $CDCC$ residents, so $CDCD$ is not the unique best response to itself, although $b/c=5>\bar q/q=3/2$. Under Shunning in both situations with no errors, every fraction of good players is a rest point of the honest residents' reputation dynamics, so the equilibrium of reputations is not determined. The bound $p<1$ is needed: at $p=1$ no interaction is private, so $DDDC$ earns exactly as much as $DDDD$ in both populations, and $DDDD$ is not the unique best response to itself. Since $\bar q=p+(1-p)q$, $\bar q/q=1+p(1-q)/q$, which is less than $1/q$ because $p(1-q)<1-q$ for $p<1$ and $q<1$.

## Sources

- H. Ohtsuki, Y. Iwasa and M. A. Nowak, "Reputation effects in public and private interactions", PLoS Computational Biology 11 (2015), e1004527, Introduction, Models and Results (ESS thresholds and supporting norms, Figs. 2–3), and S1 Text, Sections 1.1 (model, error rates and continuation probability, Table A), 2.3 (best response action rule), 3.4 (classification of ESS) and 4.1 (the reduced model, Table G), <https://doi.org/10.1371/journal.pcbi.1004527>, PMCID PMC4659694.
