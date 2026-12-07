# Typing of Boolean PCF

`HasType Γ M τ` is the judgement $\Gamma \vdash M : \tau$ of the
standard simple typing, where the context $\Gamma$ lists the types of de Bruijn indices `0, 1, …`:
$\mathbf{fail}$ has every type; $()$ has type $\mathbf{unit}$; $\mathbf{true}$ and
$\mathbf{false}$ have type $\mathbf{bool}$; a variable has its type in $\Gamma$; $\lambda x.M$ has
type $\tau_1 \to \tau_2$ if $\Gamma, x : \tau_1 \vdash M : \tau_2$; $M_1\,M_2$ has type $\tau$ if
$M_1 : \tau_2 \to \tau$ and $M_2 : \tau_2$; $\mathbf{fix}(f, x, M)$ has type
$\tau_1 \to \tau_2$ if $\Gamma, f : \tau_1 \to \tau_2, x : \tau_1 \vdash M : \tau_2$; and
$\mathbf{if}\ M_0\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2$ has type $\tau$ if
$M_0 : \mathbf{bool}$, $M_1 : \tau$ and $M_2 : \tau$.
