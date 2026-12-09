# Stem cell division model general rates

Stem-cell division model with general fate probabilities. In the division model with lifetimes
of rate `λ` and fate probabilities `rPlus`, $1-\mathit{rPlus}-\mathit{rMinus}$ and `rMinus`, for any
finite initial count `N₀` the stem count is a time-homogeneous Markov birth–death process: its
transition probabilities are the convolutions of Kendall's law with birth rate
$\mathit{rPlus} \cdot \lambda$ and death rate $\mathit{rMinus} \cdot \lambda$ per cell, its
generator has birth rate $\mathit{rPlus} \cdot \lambda \cdot n$ and death rate
$\mathit{rMinus} \cdot \lambda \cdot n$, and its integrable count has mean
$N_0 \cdot \exp((\mathit{rPlus}-\mathit{rMinus}) \cdot \lambda \cdot t)$. Homeostatic criticality is
the positive balance $\mathit{rPlus} = \mathit{rMinus} = r > 0$, under which this mean stays `N₀`.

These clauses are derived here: Klein and Simons (Development 138 (2011), Box 2) treat only the
balanced case, and the Supplementary Information of Clayton et al. (Nature 446 (2007)) could not be
read.
