# Eisenberg–Noe clearing vectors

Consider $n$ financial institutions (nodes). Node $i$ holds outside assets $c_i$, owes the outside sector $b_i$, and owes node $j \ne i$ the nominal amount $\bar p_{ij}$, all real numbers of any sign; its total nominal obligation is $\bar p_i = b_i + \sum_{j \ne i} \bar p_{ij}$. The *relative liabilities matrix* $A = (a_{ij})$ has $a_{ij} = \bar p_{ij} / \bar p_i$ for $j \ne i$, read as $0$ when $\bar p_i = 0$, and $a_{ii} = 0$. A shock is any vector $x \in \mathbb{R}^n$. Debts have equal priority, a defaulting node pays its creditors in proportion to the nominal amounts owed, and equity holders are paid only from a positive net worth. A *clearing vector* for the shock $x$ is a vector $p \in \mathbb{R}^n_+$ with

$$
p_i = \min\Big( \bar p_i,\ \Big( c_i - x_i + \sum_j a_{ji} p_j \Big)^+ \Big) \qquad \text{for every } i ,
$$

so that $p_i$ is the total payment of node $i$, and node $i$ pays $a_{ij} p_i$ to node $j$.

## Remarks

The source's claims beyond the statement above. Glasserman and Young state the model for nonnegative data and bounded shocks: “$\bar p_{ij} \ge 0$ represents the payment due from node $i$ to node $j$ at the end of the current period and $\bar p_{ii} = 0$ for every $i$”, “$c_i \ge 0$ represents the total payments due from nonfinancial entities to node $i$” and “$b_i \ge 0$ represents the total payments due from node $i$ to nonfinancial entities” (Section 5, p. 794), and “A shock realization will be represented by an $n$-vector $x = (x_1, x_2, \dots, x_n)$ where $0 \le x_i \le c_i$ for $1 \le i \le n$” (Section 5, p. 795).

## Depends on

- The definition uses only the notions introduced on this page.

## Proof depends on

- The page states definitions only; nothing on it needs a proof.

## Sources

- P. Glasserman and H. P. Young, “Contagion in financial networks”, *Journal of Economic Literature* 54(3) (2016), 779–831, <https://doi.org/10.1257/jel.20151228>; authors’ copy in the LSE repository: <http://researchonline.lse.ac.uk/68681/1/Young_Contagion%20in%20financial.pdf>: Section 5 (the network model, the relative liabilities matrix and the chain-of-obligations assumption), Section 5.1 (clearing payments (4)–(7), existence, the fictitious default algorithm (8) with its convergence argument and the appeal to Tarski's theorem) and Section 5.3 (recovery functions and the clearing condition (10)).
- L. Eisenberg and T. H. Noe, “Systemic risk in financial systems”, *Management Science* 47(2) (2001), 236–249, <https://doi.org/10.1287/mnsc.47.2.236.9835>: the original model.
- L. C. G. Rogers and L. A. M. Veraart, “Failure and rescue in an interbank network”, *Management Science* 59(4) (2013), 882–898, <https://doi.org/10.1287/mnsc.1120.1569>: default costs through a recovery function.
