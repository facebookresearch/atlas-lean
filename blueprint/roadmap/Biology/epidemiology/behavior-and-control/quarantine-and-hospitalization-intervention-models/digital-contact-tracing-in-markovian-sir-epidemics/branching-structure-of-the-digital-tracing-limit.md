# Branching structure of the digital-tracing limit

This page concerns the limit process that describes the early phase of a Markovian SIR epidemic with app-based digital contact tracing. It asks whether that process is a branching process, and in which units it can be described as one.

In a homogeneously mixing population, a Markovian SIR epidemic has contact rate $\beta$, natural recovery rate $\gamma$ and diagnosis rate $\delta$. Each individual independently uses a tracing app with probability $\pi \in (0,1]$. When an infectious app-user is diagnosed, all app-using contacts (infector and infectees) are instantly traced, tested and isolated, and those who were infected trigger tracing among their own app-using contacts, and so on.

The limit is the process $E_D$ that this epidemic, started from one infective, approaches on finite time intervals as the population size tends to infinity. In $E_D$, each alive (infectious) individual gives birth to app-users at rate $\beta\pi$ and to non-app-users at rate $\beta(1-\pi)$, and stops giving births when it recovers naturally (rate $\gamma$) or is diagnosed (rate $\delta$). When an app-user is diagnosed, all its app-using offspring, and its parent if that parent is an app-user, are diagnosed at the same time, and so on, also through individuals who have already recovered.

An app-using component is a maximal transmission chain of app-users: it starts from an app-user root infected by a non-app-user and contains every app-user infected along chains of app-users from that root. A macro-individual is either an app-using component or a non-app-user. The offspring of a component are the non-app-users that its members infect. The offspring of a non-app-user are the non-app-users it infects and the new components whose roots it infects.

**Proposition.** The limit is not a branching process in individuals, but it is a two-type branching process in macro-individuals: type 1 is an app-using component (a maximal transmission chain of app-users) and type 2 is a non-app-user.

## Expansion

Tracing creates dependence along app-user chains, because an app-user can be traced through its infector or through any of its infectees. Grouping a whole app-using chain into one macro-individual removes the dependence, since tracing never crosses between a component and a non-app-user. The component starts from an app-user root and grows as a birth process at rate $\beta\pi$ per infective, and the whole component is removed at the first diagnosis.

## Sources

- Tom Britton and Dongni Zhang, "Epidemic models with digital and manual contact tracing", Advances in Applied Probability 57 (2025), 1430–1455, <https://doi.org/10.1017/apr.2025.15>; numbering as in arXiv:2211.12869: Section 3.1, the discussion of app-using components before the proposition on the limit process (label prop:earlyapprox_dct), and Section 4.1.
