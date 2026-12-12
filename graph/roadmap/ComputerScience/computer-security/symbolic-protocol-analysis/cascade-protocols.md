# Cascade protocols

Each user $A$ has a public encryption operator $E_A$ and a private decryption operator $D_A$ with $E_A D_A = D_A E_A = 1$. A word over these operators *reduces* by deleting factors $E_A D_A$ and $D_A E_A$ until none is left, giving its unique reduced form. A *two-party cascade
protocol* $T$ is given by words $\bar\alpha_1, \dots, \bar\alpha_t$ and $\bar\beta_1, \dots, \bar\beta_{t'}$ ($t' \in \{t, t - 1\}$) over placeholders for $E_X, E_Y, D_X$ (for the $\bar\alpha_i$) and $E_X, E_Y, D_Y$ (for the
$\bar\beta_j$); substituting users $A, B$ gives $\alpha_i(A, B)$ and $\beta_j(A, B)$, assumed reduced.

## Remarks

The source's claims beyond the statement above. On the exchange: "When user $X$ wants to transmit a secret plaintext $M$ to user $Y$, they exchange message according to $T$ in the following way: $X$ sends $Y$ the message $\alpha_1(X, Y)M$; $Y$ applies $\beta_1(X, Y)$ to the received message and sends it to $X$; $X$ applies $\alpha_2(X, Y)$ to the received message and sends it to $Y$; $Y$ applies $\beta_2(X, Y)$ to the received message and sends it to $X$; [...]" (Section II-B, after Definition 1.) On the messages: "Define $N_1(X, Y) = \alpha_1(X, Y)$, $N_{2j}(X, Y) = \beta_j(X, Y)N_{2j-1}(X, Y)$, $1 \le j \le t'$, $N_{2i+1}(X, Y) = \alpha_{i+1}(X, Y)N_{2i}(X, Y)$, $1 \le i \le t - 1$. When $X$ wishes to send a plaintext $M$ to $Y$, the messages exchanged are then $N_i(X, Y)M$, where $i = 1, 2, \dots, t + t'$." (Section II-B, Definition 2.) On security: "Let $E$ be the set of all $E_A$ and $D$ the set of all $D_A$. Let $X, Y, Z$ denote distinct user names." "Define $\Sigma_1(Z) = E \cup \{D_Z\}$, $\Sigma_2 = \{\alpha_i(A, B) \mid$ for all $A \ne B$ and $i \ge 2\}$, $\Sigma_3 = \{\beta_i(A, B) \mid$ for all $A \ne B$ and $i \ge 1\}$. We will say that $T$ is *insecure* if some $\gamma \in (\Sigma_1(Z) \cup \Sigma_2 \cup \Sigma_3)^*$ exists such that $\gamma N_i(X, Y) = \lambda$ for some $N_i(X, Y)$; $T$ is *secure* otherwise." (Section II-B, Definition 3.)

## Sources

- D. Dolev and A. C. Yao, "On the security of public key protocols", *IEEE Transactions on Information Theory* 29(2):198–208, 1983, copy at <https://www.cs.huji.ac.il/~dolev/pubs/dolev-yao-ieee-01056650.pdf>: Section II-A (operators and reduction) and Section II-B, Definitions 1–3.
