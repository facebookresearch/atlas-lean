# Order invariance of PADE state transition graphs

This page concerns how the qualitative dynamics of a piecewise-affine differential equation (PADE) model of a genetic regulatory network depends on its parameters. It asks which information about the synthesis, degradation and threshold constants determines the state transition graph of the model.

**Model.** A piecewise-affine differential equation (PADE) model of a genetic regulatory network with concentrations $x \in \Omega \subset \mathbb{R}_{\ge 0}^n$ has the form

$$\dot x_i = \sum_{l \in L_i} \kappa_{il}\, b_{il}(x) - \gamma_i x_i, \qquad i = 1, \dots, n,$$

with synthesis constants $\kappa_{il} > 0$, degradation constants $\gamma_i > 0$, and regulation functions $b_{il}(x) \in \{0, 1\}$ that are Boolean combinations of step functions $s^+(x_j, \theta_j) = 1$ if $x_j > \theta_j$ and $0$ if $x_j < \theta_j$, with $s^- = 1 - s^+$. At thresholds the step functions are replaced by the interval extension $S^\pm(\theta_j, \theta_j) = [0, 1]$, turning the system into a differential inclusion (Filippov solutions). Away from the threshold, $S^\pm$ takes the value $[1,1]$ where $s^\pm = 1$ and $[0,0]$ where $s^\pm = 0$. Replacing each step function in $b_{il}$ by its extension gives the interval-valued regulation function $B_{il}$, with values in $\{[0,0],[0,1],[1,1]\}$.

**Partition.** Let $\Theta_i = \{\theta_{ij}\}$ be the thresholds of $x_i$ and $\Lambda_i = \{\sum_{l \in B} \kappa_{il} / \gamma_i : B \subseteq L_i\}$ its **focal values**. The hyperplanes $x_i = c$, $c \in \Theta_i \cup \Lambda_i$, define a rectangular partition $\mathcal{D}$ of $\Omega$ into domains (open boxes and their lower-dimensional faces). Each domain is a product $D = D_1 \times \dots \times D_n$. Each $D_i$ is either a single value in $\Theta_i \cup \Lambda_i$ or the open interval between two consecutive such values. In each domain $D$ the interval-valued regulation functions are constant, $B_{il}(x) = B_{il}(D)$.

**State transition graph.** The qualitative dynamics is the graph on $\mathcal{D}$ with an edge (transition) $D \to D'$ when some solution starting in $D$ reaches $D'$ without leaving $D \cup D'$. For $D, D' \in \mathcal{D}$, let $F_i(D, D') = \sum_{l \in L_i} \kappa_{il} B_{il}(D) - \gamma_i D'_i$, evaluated in interval arithmetic. The transitions of the graph are determined by conditions on the signs of $F_i$.

**Parametrizations.** The parameters of the model are the synthesis constants $\kappa_{il}$, the degradation constants $\gamma_i$ and the thresholds $\theta_{ij}$. They determine the sets $\Theta_i$ and $\Lambda_i$. A **parametrization** is a choice, for every $i$, of a total order on $\Theta_i \cup \Lambda_i$. Each parametrization defines a region of parameter space: the parameter values that realize these orders.

**Theorem.** The signs of $F_i$, hence all transitions and the whole state transition graph, are invariant over each region of parameter space defined by a total order on $\Theta_i \cup \Lambda_i$ for every $i$. Qualitative behaviour therefore depends only on finitely many parametrizations (orderings), not on exact parameter values.

## Remarks

The source's claims beyond the statement above. Finitely many orderings yield finitely many transition graphs, and a temporal-logic property (e.g. a time-series observation encoded in CTL) holds for all models of a parametrization iff it holds on that graph (Batt et al. 2010, Section 3.2). Encoding the orderings symbolically and model checking all of them at once avoids enumerating parametrizations, which is how the method tests consistency of a synthetic five-gene network with expression data and searches for re-engineered parametrizations (Batt et al. 2010, Abstract; the network has five genes, Section 2.1).

## Sources

- G. Batt, M. Page, I. Cantone, G. Goessler, P. Monteiro, H. de Jong, "Efficient parameter search for qualitative models of regulatory networks using symbolic model checking", Bioinformatics (2010), Abstract, Section 2.1, Section 2.3, Equation (1), Section 3.1, Equations (2)–(3) and final paragraph, Section 3.2 (credited there to Batt et al., 2008), <https://doi.org/10.1093/bioinformatics/btq387> (PMC2935427).
