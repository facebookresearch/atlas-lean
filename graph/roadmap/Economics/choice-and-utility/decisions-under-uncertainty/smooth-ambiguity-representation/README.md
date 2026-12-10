# Smooth ambiguity preferences

A smooth ambiguity preference evaluates an act by computing its expected utility under each probability model the decision maker considers possible, transforming each value by a continuous strictly increasing function $\varphi$, and averaging under a subjective second-order probability over models:

$$V(f) = \int_\Delta \varphi\big(\int_S u \circ f\, d\pi\big)\, d\mu(\pi).$$

## Idea

The representation separates three things: risk attitude (the utility $u$), the perceived ambiguity (the spread of the second-order belief $\mu$ across models), and the attitude toward ambiguity (the curvature of $\varphi$). With a linear $\varphi$ it reduces to subjective expected utility under the averaged model. The theorem derives it from expected utility on lotteries, subjective expected utility on bets about the model, and a consistency link between the two.

## Statements

- [Smooth ambiguity representation theorem](smooth-ambiguity-representation-theorem.md)

## Sources

- P. Klibanoff, M. Marinacci and S. Mukerji, "A smooth model of decision making under ambiguity", *Econometrica* 73(6) (2005), 1849–1892, <https://doi.org/10.1111/j.1468-0262.2005.00640.x>.
