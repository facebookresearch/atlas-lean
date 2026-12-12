# Take–grant protection graphs

A *protection graph* is a finite directed graph whose vertices are *subjects* (active entities) or *objects* (passive entities), with at most one edge from a vertex
$a$ to a vertex $b$, labelled by a nonempty subset $\lambda(a, b)$ of a finite set of rights $R \supseteq \{r, w, t, g\}$ (read, write, take, grant). An empty label means
that there is no edge.

## Remarks

The source's claims beyond the statement above. On the de jure rules, which rewrite a protection graph $G_0$ into a graph $G_1$: "*take*: Let $x$, $y$, and $z$ be three distinct vertices in a protection graph $G_0$, and let $x$ be a subject. Let there be an edge from $x$ to $y$ labelled $\gamma$ with $t \in \gamma$, an edge from $y$ to $z$ labelled $\beta$, and $\alpha \subseteq \beta$. Then the *take* rule defines a new graph $G_1$ by adding an edge to the protection graph from $x$ to $z$ labelled $\alpha$." (Section 2.) "*grant*: Let $x$, $y$, and $z$ be three distinct vertices in a protection graph $G_0$, and let $x$ be a subject. Let there be an edge from $x$ to $y$ labelled $\gamma$ with $g \in \gamma$, an edge from $x$ to $z$ labelled $\beta$, and $\alpha \subseteq \beta$. Then the *grant* rule defines a new graph $G_1$ by adding an edge to the protection graph from $y$ to $z$ labelled $\alpha$." (Section 2.) "*create*: Let $x$ be any subject in a protection graph $G_0$ and let $\alpha \subseteq R$. Create defines a new graph $G_1$ by adding a new vertex $y$ to the graph and an edge from $x$ to $y$ labelled $\alpha$." (Section 2.) "*remove*: Let $x$ and $y$ be any distinct vertices in a protection graph $G_1$ such that $x$ is a subject. Let there be an explicit edge from $x$ to $y$ labelled $\beta$, and let $\alpha \subseteq R$. Then *remove* defines a new graph $G_1$ by deleting the $\alpha$ labels from $\beta$. If $\beta$ becomes empty as a result, the edge itself is deleted." (Section 2.) On reachability by these rules: "there exist protection graphs $G_1, \dots, G_n$ such that $G_0 \vdash^* G_n$ using only de jure rules" (Section 2, definition of $\mathrm{can{\cdot}share}$).

## Sources

- M. Bishop, "Conspiracy and information flow in the take-grant protection model", *Journal of Computer Security* 4(4):331–359, 1996, author copy at <http://nob.cs.ucdavis.edu/bishop/papers/1996-jcs/tgconsp.pdf>: Section 2, the protection graph and the de jure rules take, grant, create and remove. The source draws each rule with an edge labelled $\alpha$; the empty-label convention above makes Create and Remove total on graphs with nonempty labels.
