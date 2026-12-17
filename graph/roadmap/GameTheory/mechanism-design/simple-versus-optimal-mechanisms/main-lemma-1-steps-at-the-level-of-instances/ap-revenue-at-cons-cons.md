# Ap Revenue At cons cons

Unfolds `apRevenueAt (Fin.cons μ₀ (Fin.cons μ₁ ν)) p` as `p * (1 - leftCDF μ₀ p * leftCDF μ₁
p * ∏ i, leftCDF (ν i) p)`.
