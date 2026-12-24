# Dimension-increasing transitions in PADE models

This page concerns the state transition graph that abstracts the dynamics of a piecewise-affine differential equation (PADE) model of a genetic regulatory network. It answers this question: when does the graph have a transition from a domain to a higher-dimensional domain whose boundary contains it?

**Model.** A piecewise-affine differential equation (PADE) model of a genetic regulatory network with concentrations $x \in \Omega \subset \mathbb{R}_{\ge 0}^n$ has the form

$$\dot x_i = \sum_{l \in L_i} \kappa_{il}\, b_{il}(x) - \gamma_i x_i, \qquad i = 1, \dots, n,$$

with synthesis constants $\kappa_{il} > 0$, degradation constants $\gamma_i > 0$, and regulation functions $b_{il}(x) \in \{0, 1\}$ that are Boolean combinations of step functions $s^+(x_j, \theta_j) = 1$ if $x_j > \theta_j$ and $0$ if $x_j < \theta_j$, with $s^- = 1 - s^+$. At thresholds the step functions are replaced by the interval extension $S^\pm(\theta_j, \theta_j) = [0, 1]$, turning the system into a differential inclusion (Filippov solutions). Away from the threshold, $S^\pm$ takes the value $[1,1]$ where $s^\pm = 1$ and $[0,0]$ where $s^\pm = 0$. Replacing each step function in $b_{il}$ by its extension gives the interval-valued regulation function $B_{il}$, with values in $\{[0,0],[0,1],[1,1]\}$.

**Partition.** Let $\Theta_i = \{\theta_{ij}\}$ be the thresholds of $x_i$ and $\Lambda_i = \{\sum_{l \in B} \kappa_{il} / \gamma_i : B \subseteq L_i\}$ its **focal values**. The hyperplanes $x_i = c$, $c \in \Theta_i \cup \Lambda_i$, define a rectangular partition $\mathcal{D}$ of $\Omega$ into domains (open boxes and their lower-dimensional faces). Each domain is a product $D = D_1 \times \dots \times D_n$. Each $D_i$ is either a single value in $\Theta_i \cup \Lambda_i$, when $D$ lies in a threshold or focal plane of $x_i$, or the open interval between two consecutive such values. In each domain $D$ the interval-valued regulation functions are constant, $B_{il}(x) = B_{il}(D)$. For a domain $D$, $\partial D$ denotes the boundary of $D$ in its supporting hyperplane.

**State transition graph.** The qualitative dynamics is the graph on $\mathcal{D}$ with an edge $D \to D'$ when some solution starting in $D$ reaches $D'$ without leaving $D \cup D'$. A transition $D \to D'$ is **dimension-increasing** when $D'$ has a higher dimension than $D$ and $D \subseteq \partial D'$. For $D, D' \in \mathcal{D}$, let $F_i(D, D') = \sum_{l \in L_i} \kappa_{il} B_{il}(D) - \gamma_i D'_i$, evaluated in interval arithmetic. It represents the flow in $D$ infinitely close to $D'$.

**Proposition.** Let $D, D' \in \mathcal{D}$ with $D \subseteq \partial D'$. Then $D \to D'$ is a dimension-increasing transition iff (1) for every $i$ with $D_i = D'_i$ equal to a value in $\Theta_i \cup \Lambda_i$, $0 \in F_i(D', D)$; and (2) for every $i$ with $D_i \ne D'_i$, some $\alpha > 0$ satisfies $\alpha \in F_i(D', D)\,(D'_i - D_i)$. Here the product is taken in interval arithmetic.

## Sources

- G. Batt, M. Page, I. Cantone, G. Goessler, P. Monteiro, H. de Jong, "Efficient parameter search for qualitative models of regulatory networks using symbolic model checking", Bioinformatics (2010), Section 2.3, Equations (1)–(3), Section 3.1, Proposition 1 (proof in Section 3 of the Supplementary Material), <https://doi.org/10.1093/bioinformatics/btq387> (PMC2935427).
