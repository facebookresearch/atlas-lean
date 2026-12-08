# The log joint kernel is affine in the word counts

For a multinomial naive Bayes model on a
finite vocabulary $W$, with prior weights $\pi_c$ and word probabilities $\theta_{cw}$, if
$\pi_c > 0$ and $\theta_{cw} > 0$ for all $w$, then
$\log J(c, x) = \log \pi_c + \sum_w x_w \log \theta_{cw}$ for all word counts $x$, where
$J(c, x) = \pi_c \prod_w \theta_{cw}^{x_w}$ is the joint mass kernel, which omits the document's
multinomial coefficient.
