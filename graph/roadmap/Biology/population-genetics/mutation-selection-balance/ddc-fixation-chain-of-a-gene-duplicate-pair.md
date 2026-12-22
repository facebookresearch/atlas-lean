# Fixation chain of a duplicate gene pair in the duplication–degeneration–complementation model

Fix a natural number $z \in \mathbb{N}$, the number of independently mutable subfunctions of a gene, a rate $\mu_r > 0$ at which
mutation eliminates one subfunction of a gene copy, and a rate $\mu_c > 0$ at which mutation of the coding region of a
gene copy produces a null allele, which lacks every subfunction. A state of the two gene copies $1$ and $2$ is a tuple
$S = (S_1, \ldots, S_z)$ of nonempty sets $S_j \subseteq \{1, 2\}$, where $S_j$ is the set of copies that retain
subfunction $j$; copy $c$ is the sole carrier of subfunction $j$ when $S_j = \{c\}$. A state is resolved by
*nonfunctionalization* when some copy belongs to no $S_j$, and by *subfunctionalization* when each copy is the sole
carrier of at least one subfunction; every other state is unresolved. In an unresolved state $S$ the permitted
fixations are:

- for each $j$ and each copy $c \in S_j$ with $S_j \ne \{c\}$, the loss of subfunction $j$ by copy $c$, at rate
  $\mu_r$, which leads to the state with $S_j$ replaced by $S_j \setminus \{c\}$;
- for each copy $c$ that is the sole carrier of no subfunction, a null mutation of copy $c$, at rate $\mu_c$, which
  leads to the state with $c$ removed from every $S_j$.

The fixation chain of the duplication–degeneration–complementation (DDC) model is a
[finite-state Markov chain](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
$X_0, X_1, \ldots$ on these states with $X_0$ the state with $S_j = \{1, 2\}$ for every $j$, whose transition matrix
moves an unresolved state $S$ to each state $S'$ with probability the sum of the rates of the permitted fixations of
$S$ that lead to $S'$, divided by the sum of the rates of all permitted fixations of $S$, and keeps every resolved state
where it is.

## Remarks

The model is Force, Lynch, Pickett, Amores, Yan and Postlethwait's for the qualitative subfunctionalization of a
recently duplicated gene. Both copies have $z$ independently mutable subfunctions, all of them essential, at least in
single copy, and all of them mutating at the same rate $u_r$ to alleles lacking the relevant subfunction, and null
mutations arise in the coding region at rate $u_c$, so that the null mutation rate of a copy is $u_c + zu_r$;
beneficial mutations are rare relative to degenerative mutations, and when the product of population size and genic
mutation rate is below $0.01$ all allele frequencies evolve in an effectively neutral manner, so that the rate of
fixation of a mutation in the population is approximately the rate of mutation of the gene (Force et al., pp.
1534–1535). The first fixation event, assuming more than one subfunction, leaves the gene surviving, not a pseudogene,
with probability the total regulatory-region mutation rate divided by the total mutation rate for the two copies,
$zu_r/(u_c + zu_r)$, their (1). After one of the $z$ subfunctions has been eliminated from the first copy, the second
copy must maintain it, because complete loss of an essential subfunction from both duplicates would be lethal, so that
the permissible mutation rate of the second copy becomes $(z - 1)u_r$, null mutations can still occur in the remaining
$z - 1$ subfunctions or in the coding region of the first copy, and the total rate for the second event is
$u_c + 2(z - 1)u_r$ (p. 1535). In phase II of the model, duplicates preserved by subfunctionalization go on to resolve
their remaining redundant subfunctions (p. 1534).

Lynch and Force write $\mu_r$ for the rate at which single subfunctions are eliminated by mutation and $\mu_c$ for the
rate of origin of complete loss-of-function alleles, mutations that eliminate all subfunctions at once, and ignore
rare beneficial mutations (p. 461). A pair of duplicates then has one of two fates: nonfunctionalization, when one
locus fixes a null allele, by the loss of the coding region or by the sequential loss of all the subfunctions of one
copy, and subfunctionalization, when the two loci fix complementary loss-of-subfunction mutations, which preserve both
copies (pp. 461–462). Their Figure 1 shows, for two subfunctions and with the copies unlabeled, the rates $2\mu_r$,
$2\mu_r$ and $2\mu_c$ out of the initial state and $\mu_r$, $\mu_c$ and $\mu_r$ out of a state in which one copy has
lost one subfunction (p. 461). For small populations the fate of the pair is approximated by a neutral model that
tallies the alternative series of mutational events at the two loci (p. 462), and under effective neutrality the rate
of fixation of a mutation at a locus is the genic mutation rate (p. 463). They view the classical model of gene
duplication as the special case of the DDC model with a single function per gene (p. 462). Both papers compare the two
rates through the ratio of $u_r$ to $u_c$ (Force et al., Figure 2; Lynch and Force, Figures 3 and 6).

## Expansion

The following are derived here, not stated in the sources.

- The definition is consistent. A copy in no $S_j$ is the sole carrier of no subfunction, so no state is resolved both
  ways. In an unresolved state a permitted loss has $S_j = \{1, 2\}$ and a permitted null mutation removes a copy that
  every $S_j$ containing it shares with the other copy, so every $S_j$ stays nonempty. Some copy $c$ is the sole
  carrier of no subfunction, and $c$ belongs to some $S_j$, which is then $\{1, 2\}$; so the loss of $j$ by $c$ is
  permitted, the rates of an unresolved state sum to at least $\mu_r > 0$, and its row of the transition matrix sums
  to $1$. For $z \ge 1$ the initial state is unresolved; for $z = 0$ the unique empty tuple
  is already resolved by nonfunctionalization (vacuously) and absorbing.
- The chain is resolved after at most $z$ fixations. A state has at least $z$ pairs $(j, c)$ with $c \in S_j$, and
  exactly $z$ only when every $S_j$ is a singleton, which makes it resolved; the initial state has $2z$ pairs, and every
  permitted fixation removes at least one. So the probabilities of the two resolutions sum to $1$.
- For $z = 1$ every permitted fixation of the initial state, the loss of the subfunction by either copy or a null
  mutation of either copy, leaves one copy with no subfunction, so the chain is resolved by nonfunctionalization at the
  first fixation with probability $1$.
- For $z = 2$, summed over the two copies, the permitted fixations of the initial state are the loss of subfunction
  $1$ at rate $2\mu_r$, the loss of subfunction $2$ at rate $2\mu_r$ and a null mutation at rate $2\mu_c$, the rates of
  Lynch and Force's Figure 1, with total rate $2\mu_c + 4\mu_r$. In a state in which copy $1$ has lost one
  subfunction, the permitted fixations are the loss of the other subfunction by copy $2$, at rate $\mu_r$, which
  leads to subfunctionalization with probability $\mu_r/(\mu_c + 2\mu_r)$, and the null mutation of copy $1$, at rate
  $\mu_c$, and its loss of its last subfunction, at rate $\mu_r$, which both lead to the state in which copy $1$ belongs
  to no $S_j$, with probability $(\mu_c + \mu_r)/(\mu_c + 2\mu_r)$. The chain thus merges two of the figure's
  nonfunctionalized outcomes into one state.
- A continuous-time chain that leaves each unresolved state at the permitted fixations' rates has this chain as its
  jump chain, so its probabilities of the two resolutions are the same.

Statement prerequisites:

- [Finite-state Markov chain with a given transition matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)

## Sources

- A. Force, M. Lynch, F. B. Pickett, A. Amores, Y.-L. Yan and J. Postlethwait, "Preservation of duplicate genes by complementary, degenerative mutations", *Genetics* 151 (1999), 1531–1545, <https://doi.org/10.1093/genetics/151.4.1531>: phases I and II of the DDC model, pp. 1533–1534; "The probability of subfunctionalization", pp. 1534–1535, the assumptions, (1) and the rates of the second event; Figure 2, p. 1535.
- M. Lynch and A. Force, "The probability of duplicate gene preservation by subfunctionalization", *Genetics* 154 (2000), 459–473, <https://doi.org/10.1093/genetics/154.1.459>: Figure 1 and "Background", pp. 461–462; "The classical model" and "Two subfunctions", pp. 462–463; Figures 3 and 6, pp. 464 and 466.
