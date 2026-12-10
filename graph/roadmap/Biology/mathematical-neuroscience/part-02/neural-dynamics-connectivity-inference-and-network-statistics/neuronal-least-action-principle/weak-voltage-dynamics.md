# Weak voltage dynamics

For a network with input weights $W_{\mathrm{in}}$, recurrent weights $W_{\mathrm{net}}$ and time
constant $\tau$, input rates given as differences of measures $\mu_{j,1} - \mu_{j,2}$, functionals
$r_{\mathrm{net},j}$ and $e_i$ on test functions (independent of $u$), and a voltage path $u$: the
statement that for every network neuron $i$ and every infinitely differentiable, compactly supported
$\varphi$, $-\tau \int u_i\,\varphi'\,dt = -\int u_i\,\varphi\,dt + \sum_j
W_{\mathrm{in},ij}\big(\int \varphi\,d\mu_{j,1} - \int \varphi\,d\mu_{j,2}\big) + \sum_j
W_{\mathrm{net},ij}\,r_{\mathrm{net},j}(\varphi) + e_i(\varphi)$, the weak form of $\tau\dot u =
-u + W_{\mathrm{in}} r_{\mathrm{in}} + W_{\mathrm{net}} r_{\mathrm{net}} + e$. By convention the
integral of a non-integrable function is $0$.
