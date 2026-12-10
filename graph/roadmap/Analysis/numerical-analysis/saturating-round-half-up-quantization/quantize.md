# Quantize

For a real step $\Delta$, integer limits $k_{\min}, k_{\max}$ and a real input $x$, let $r = \operatorname{round}(x / \Delta) = \lfloor x/\Delta + 1/2 \rfloor$ be the nearest integer to $x / \Delta$ with ties toward $+\infty$, where real division by zero is $0$ (so $r = 0$ when $\Delta = 0$). The saturating code is $\mathrm{code} = \max(k_{\min}, \min(k_{\max}, r))$, and the reconstructed (quantized) value is $\Delta \cdot \mathrm{code}$.
