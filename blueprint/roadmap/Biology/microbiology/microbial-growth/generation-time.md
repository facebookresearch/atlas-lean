# Generation time in exponential growth

In a continuous population model, choose a nondegenerate real time interval $I$, a reference time $t_0\in I$, an initial
population size or cell density $N_0>0$, and $g>0$. The population has **exponential growth with generation time** $g$ if

$$N(t)=N_0\,2^{(t-t_0)/g}\qquad(t\in I).$$

Here $N(t_0)=N_0$. The **generation time**, also called the population doubling time, is $g$: whenever $t,t+g\in I$,
$N(t+g)=2N(t)$. The number of generations relative to the reference time is $n=(t-t_0)/g$; for a whole number $n\ge0$
with $t_0+ng\in I$, the discrete counts satisfy $N(t_0+ng)=N_0 2^n$.

The continuous quantity models a population size or density; it does not assert that observed integer cell counts vary
continuously. Within the model, $n=\log_2(N(t)/N_0)$ and $g=(t-t_0)/n$ for $t>t_0$. The model describes balanced
exponential growth under fixed conditions, not every phase of a culture.

## Depends on

## Proof depends on

## Sources

- N. Parker, M. Schneegurt, A.-H. Thi Tu, P. Lister and B. M. Forster, *Microbiology*, OpenStax, 2016: Section 9.1, How Microbes Grow, "Generation Time" (generation or doubling time of prokaryotes; $N_n=N_0 2^n$ with $n$ the number of generations) and "The Log Phase" (exponential increase with a generation time set by organism and conditions), <https://openstax.org/books/microbiology/pages/9-1-how-microbes-grow>. The displayed continuous model interpolates the discrete law and allows an arbitrary reference time.
