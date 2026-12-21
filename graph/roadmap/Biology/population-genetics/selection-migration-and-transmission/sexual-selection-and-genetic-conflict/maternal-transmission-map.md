# Female infection frequency under maternal transmission

The following life cycle motivates the model specified here.
In a deterministic population with discrete generations, let $c\in[0,1]$
be the fraction of females carrying the element. Infected and uninfected
mothers have constant reproductive weights $w_I,w_U>0$, respectively.
An infected mother transmits the element to a fraction $1-\mu$ of her
viable offspring, with $0\le\mu<1$. An uninfected mother never transmits it.
The daughter fraction is independent of infection, and there is no other
infection-dependent survival between census and reproduction.

The model excludes paternal effects on reproduction and transmission,
not just transmission by fathers. Paternal fertility effects, mating
effects and cytoplasmic incompatibility are outside its scope.

Put $A=(1-\mu)w_I$ and $B=w_I-w_U$. For $c\in[0,1]$, define the
female frequency update $F$ by

$$
F(c)=\frac{A c}{w_Ic+w_U(1-c)}.
$$

For initial frequency $c_0\in[0,1]$, write $c_{t+1}=F(c_t)$ for each
integer $t\ge 0$. Strict invasion from rarity means that $F(c)>c$ for
every $0<c<\delta$ for some $\delta\in(0,1]$. This deterministic model
makes no claim about persistence in a finite stochastic population.

## Sources

- The model, update rule and census conventions are specified here.
