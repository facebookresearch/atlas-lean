# Total correlation (Barlow redundancy) of a neural population response

The total correlation (multi-information) of a joint law is the Kullback–Leibler divergence from the joint law to the product of its marginals.

**Definition.** Let $N \ge 1$, let $E_1, \dots, E_N$ be measurable spaces of responses, and let $P$ be the joint probability law of a neural population response $Y = (Y_1, \dots, Y_N)$ on $\prod_{i=1}^N E_i$, with marginal laws $P_{Y_i}$ (the images of $P$ under the coordinate maps). The *total correlation* (or *multi-information* / *redundancy*) of $P$ is the Kullback–Leibler divergence, with natural logarithms, from the joint law to the product of its marginals:

$$
R(P) = D_{\mathrm{KL}}\!\left(P \,\Big\|\, \bigotimes_{i=1}^N P_{Y_i}\right) \in [0, \infty],
$$

where the value $\infty$ is allowed.

## Remarks

The source's claims beyond the statement above. For a vector $X$ of $d$ random variables, "the most direct generalization being Watanabe’s total correlation (TC), $T(X) \equiv \sum_{i=1}^{d} h(X_i) - h(X)$" (Entropy 21 (2019) 921, Section 1, eq. (1)); "Total correlation is also sometimes called multivariate mutual information, and it is the Kullback–Leibler divergence between the joint density of $X$ and the density obtained by taking the product of the marginal densities of the $X_i$." and "The total correlation is non-negative and in the case where all $d$ random variables are mutually independent we have $T(X) = 0$" (ibid., Section 1). Nadal and Parga (Cargèse 1997 lecture, section "Criteria for sensory coding") describe Barlow's redundancy reduction as seeking a code in which each neuron codes features statistically independent of those coded by the other neurons, and call the optimal such code a factorial code.

## Sources

- H. B. Barlow, "Possible principles underlying the transformations of sensory messages," in *Sensory Communication*, ed. W. A. Rosenblith, MIT Press, 1961, pp. 217–234. <https://doi.org/10.7551/mitpress/9780262518420.003.0013>
- H. B. Barlow, "Unsupervised learning," *Neural Computation* 1(3) (1989), 295–311. <https://doi.org/10.1162/neco.1989.1.3.295>
- S. Watanabe, "Information theoretical analysis of multivariate correlation," *IBM Journal of Research and Development* 4(1) (1960), 66–82. <https://doi.org/10.1147/rd.41.0066>
- T. Rowe and T. Day, "The Sampling Distribution of the Total Correlation for Multivariate Gaussian Random Variables," *Entropy* 21(10) (2019), 921, Section 1, eq. (1). <https://doi.org/10.3390/e21100921>
- J.-P. Nadal and N. Parga, "Sensory coding: information maximization and redundancy reduction," lecture at the Cargèse summer school "Neural Information Processing" (1997), section "Criteria for sensory coding", authors' copy. <http://www.lps.ens.fr/~nadal/documents/proceedings/carg97/carg97.html>
